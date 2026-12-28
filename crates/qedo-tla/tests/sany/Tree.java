import java.io.OutputStream;
import java.io.PrintStream;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import tla2sany.parser.Operators;
import tla2sany.parser.TLAplusParser;
import tla2sany.st.TreeNode;
import util.UniqueString;

/**
 * Prints the tree that SANY makes of TLA+ files, in the form that `examples/tree.rs` prints. It
 * reads each file alone, so the modules that a file extends may be missing.
 *
 * <p>Run it with `tla2tools.jar` in the class path, 1.7.4 or later.
 */
public class Tree {
  static final Map<Integer, String> KINDS = new HashMap<>();
  static final PrintStream OUT = new PrintStream(System.out, false, StandardCharsets.UTF_8);
  static final StringBuilder TEXT = new StringBuilder();
  static int indent = 0;

  /** The names of `ops.rs` for the operators that SANY calls something else. */
  static final Map<String, String> NAMES =
      Map.ofEntries(
          Map.entry("\\lnot", "~"),
          Map.entry("\\land", "/\\"),
          Map.entry("\\lor", "\\/"),
          Map.entry("\\equiv", "<=>"),
          Map.entry("/=", "#"),
          Map.entry("\\leq", "<="),
          Map.entry("\\geq", ">="),
          Map.entry("\\times", "\\X"),
          Map.entry("\\intersect", "\\cap"),
          Map.entry("\\union", "\\cup"));

  public static void main(String[] files) throws Exception {
    for (Field field : tla2sany.st.SyntaxTreeConstants.class.getFields()) {
      if (field.getType() == int.class && field.getName().startsWith("N_")) {
        KINDS.put(field.getInt(null), field.getName());
      }
    }
    try {
      // Up to 1.7.4, the operators come from a file inside the jar.
      Class<?> errors = Class.forName("tla2sany.semantic.Errors");
      Class.forName("tla2sany.configuration.Configuration")
          .getMethod("load", errors)
          .invoke(null, errors.getConstructor().newInstance());
    } catch (ClassNotFoundException | NoSuchMethodException later) {
    }
    PrintStream quiet = new PrintStream(OutputStream.nullOutputStream());
    System.setOut(quiet);
    System.setErr(quiet);
    for (String file : files) {
      tree(file);
    }
    OUT.flush();
  }

  static void tree(String file) throws Exception {
    OUT.println("=== " + file);
    try {
      TEXT.setLength(0);
      indent = 0;
      TreeNode root = parse(Files.readAllBytes(Path.of(file)));
      if (root == null) {
        TEXT.append("refused\n");
      } else {
        module(root);
      }
    } catch (Refused refused) {
      TEXT.setLength(0);
      TEXT.append("refused\n");
    } catch (RuntimeException unknown) {
      unknown.printStackTrace(OUT);
      TEXT.append("unknown node: " + unknown.getMessage() + "\n");
    }
    OUT.print(TEXT);
  }

  static TreeNode parse(byte[] source) throws Exception {
    // SANY never resets this counter, so an open comment in one file would spoil the next.
    Field brackets =
        Class.forName("tla2sany.parser.TLAplusParserTokenManager").getDeclaredField("bracketCount");
    brackets.setAccessible(true);
    brackets.setInt(null, 0);
    TLAplusParser parser = null;
    for (Constructor<?> constructor : TLAplusParser.class.getConstructors()) {
      Class<?>[] types = constructor.getParameterTypes();
      if (types.length == 1 && types[0] == java.io.InputStream.class) {
        parser =
            (TLAplusParser) constructor.newInstance(new java.io.ByteArrayInputStream(source));
      } else if (types.length == 2 && types[1] == byte[].class) {
        Class<?> level = Class.forName("tla2sany.output.LogLevel");
        Object output =
            Class.forName("tla2sany.output.SimpleSanyOutput")
                .getConstructor(PrintStream.class, level)
                .newInstance(System.err, level.getField("INFO").get(null));
        parser = (TLAplusParser) constructor.newInstance(output, source);
        break;
      }
    }
    try {
      return parser.parse() ? parser.rootNode() : null;
    } catch (Error | RuntimeException failed) {
      if (failed instanceof OutOfMemoryError) {
        throw failed;
      }
      return null;
    }
  }

  // --- printing ---

  static void line(String what, TreeNode at) {
    while (at.getLocation().beginLine() == 0 && at.heirs().length > 0) {
      at = at.heirs()[0];
    }
    TEXT.append(" ".repeat(indent)).append(what).append(' ');
    TEXT.append(at.getLocation().beginLine()).append(':');
    TEXT.append(at.getLocation().beginColumn()).append('\n');
  }

  static void note(String what) {
    TEXT.append(" ".repeat(indent)).append(what).append('\n');
  }

  static void name(TreeNode node) {
    line(image(node), node);
  }

  static String image(TreeNode node) {
    String text = node.getImage();
    return kind(node).endsWith("Op") ? operator(text) : text;
  }

  static String operator(String text) {
    String name = Operators.resolveSynonym(UniqueString.uniqueStringOf(text)).toString();
    return NAMES.getOrDefault(name, name);
  }

  static String kind(TreeNode node) {
    return KINDS.getOrDefault(node.getKind(), "");
  }

  static boolean is(TreeNode node, String kind) {
    return kind(node).equals("N_" + kind);
  }

  /** The parts of a node, without the commas, brackets and words between them. */
  static List<TreeNode> parts(TreeNode node, String... drop) {
    List<TreeNode> parts = new ArrayList<>();
    for (TreeNode part : node.heirs()) {
      if (!List.of(drop).contains(part.getImage()) || !kind(part).isEmpty()) {
        parts.add(part);
      }
    }
    return parts;
  }

  // --- units ---

  static void module(TreeNode node) {
    TreeNode[] parts = node.heirs();
    line("module", node);
    indent++;
    name(parts[0].heirs()[1]);
    for (TreeNode name : parts(parts[1], "EXTENDS", ",")) {
      name(name);
    }
    for (TreeNode unit : parts[2].heirs()) {
      unit(unit);
    }
    indent--;
  }

  static void unit(TreeNode node) {
    TreeNode[] parts = node.heirs();
    String local = parts.length > 0 && parts[0].getImage().equals("LOCAL") ? "local " : "";
    int first = local.isEmpty() ? 0 : 1;
    switch (kind(node)) {
      case "N_Module" -> module(node);
      case "N_VariableDeclaration" -> {
        line("variables", node);
        indent++;
        for (int i = 1; i < parts.length; i += 2) {
          name(parts[i]);
        }
        indent--;
      }
      case "N_ParamDeclaration", "N_Recursive" -> {
        line(is(node, "Recursive") ? "recursive" : "constants", node);
        indent++;
        for (int i = 1; i < parts.length; i += 2) {
          declaration(parts[i]);
        }
        indent--;
      }
      case "N_OperatorDefinition" -> {
        line(local + "operator", node);
        indent++;
        head(parts[first]);
        expr(parts[first + 2]);
        indent--;
      }
      case "N_FunctionDefinition" -> {
        line(local + "function", node);
        indent++;
        name(parts[first]);
        for (TreeNode part : parts) {
          if (is(part, "QuantBound")) {
            bound(part);
          }
        }
        expr(parts[parts.length - 1]);
        indent--;
      }
      case "N_ModuleDefinition" -> {
        line(local + "named instance", node);
        indent++;
        head(parts[first]);
        instance(parts[first + 2]);
        indent--;
      }
      case "N_Instance" -> {
        line(local + "instance", node);
        indent++;
        instance(parts[first]);
        indent--;
      }
      case "N_Assumption", "N_Theorem" -> {
        line(is(node, "Theorem") ? "theorem" : "assume", node);
        indent++;
        int body = 1;
        if (parts.length > 2 && parts[2].getImage().equals("==")
            || parts.length > 2 && parts[2].getImage().equals("≜")) {
          name(parts[1]);
          body = 3;
        }
        if (!sequent(parts[body])) {
          expr(parts[body]);
        }
        indent--;
      }
      case "N_UseOrHide", "" -> {}
      default -> throw new IllegalStateException(kind(node));
    }
  }

  static boolean sequent(TreeNode node) {
    return is(node, "AssumeProve") || is(node, "Label") && sequent(node.heirs()[2]);
  }

  static void declaration(TreeNode node) {
    TreeNode[] parts = node.heirs();
    int args = 0;
    TreeNode name = parts[0];
    for (TreeNode part : parts) {
      if (part.getImage().equals("_")) {
        args++;
      } else if (kind(part).endsWith("Op")) {
        name = part;
      }
    }
    line(image(name) + "/" + args, name);
  }

  static void head(TreeNode node) {
    TreeNode[] parts = node.heirs();
    if (is(node, "IdentLHS")) {
      name(parts[0]);
      for (int i = 2; i < parts.length; i += 2) {
        declaration(parts[i]);
      }
      return;
    }
    int symbol = is(node, "PrefixLHS") ? 0 : 1;
    line(operator(parts[symbol].getImage()), parts[symbol]);
    for (int i = 0; i < parts.length; i++) {
      if (i != symbol) {
        line(parts[i].getImage() + "/0", parts[i]);
      }
    }
  }

  static void instance(TreeNode node) {
    TreeNode[] parts = node.heirs();
    name(parts[1]);
    for (TreeNode part : parts) {
      if (is(part, "Substitution")) {
        line("with " + image(part.heirs()[0]), part);
        indent++;
        expr(part.heirs()[2]);
        indent--;
      }
    }
  }

  // --- expressions ---

  static void bound(TreeNode node) {
    note("bound");
    TreeNode[] parts = node.heirs();
    for (int i = 0; i < parts.length - 2; i++) {
      if (is(parts[i], "IdentifierTuple")) {
        names(parts[i]);
      } else if (!parts[i].getImage().equals(",")) {
        name(parts[i]);
      }
    }
    expr(parts[parts.length - 1]);
  }

  static void names(TreeNode node) {
    if (!is(node, "IdentifierTuple")) {
      name(node);
      return;
    }
    note("tuple of names");
    TreeNode[] parts = node.heirs();
    for (int i = 1; i < parts.length - 1; i += 2) {
      name(parts[i]);
    }
  }

  static void node(String what, TreeNode node, int... inside) {
    line(what, node);
    indent++;
    for (int i : inside) {
      expr(node.heirs()[i]);
    }
    indent--;
  }

  /** A node whose parts of interest are at `from` and every second place after it. */
  static void every(String what, TreeNode node, int from) {
    line(what, node);
    indent++;
    for (int i = from; i < node.heirs().length; i += 2) {
      expr(node.heirs()[i]);
    }
    indent--;
  }

  static void expr(TreeNode node) {
    TreeNode[] parts = node.heirs();
    switch (kind(node)) {
      case "N_Number" -> line("number " + parts[0].getImage(), node);
      case "N_Real" -> line("number " + parts[0].getImage() + "." + parts[2].getImage(), node);
      case "N_String" -> {
        String text = node.getImage().replaceAll("^\"|\"$", "");
        text = text.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r");
        line("string \"" + text + "\"", node);
      }
      case "N_GeneralId", "N_OpApplication", "N_GenInfixOp", "N_GenPostfixOp",
          "N_GenPrefixOp", "N_GenNonExpPrefixOp" -> {
        if (parts.length > 1 && is(parts[1], "IdentifierTuple")) {
          // The left side of `{<<a, b>> \\in S}`.
          line("tuple", node);
          indent++;
          for (int i = 1; i < parts[1].heirs().length - 1; i += 2) {
            line("ref " + parts[1].heirs()[i].getImage(), parts[1].heirs()[i]);
          }
          indent--;
          return;
        }
        TreeNode name = parts[parts.length - 1];
        if (!is(node, "OpApplication") && parts[0].heirs().length == 0 && !is(name, "OpArgs")) {
          line("ref " + image(name), node);
          return;
        }
        line("ref", node);
        indent++;
        reference(node);
        indent--;
      }
      case "N_Lambda" -> {
        line("lambda", node);
        indent++;
        for (int i = 1; i < parts.length - 2; i += 2) {
          name(parts[i]);
        }
        expr(parts[parts.length - 1]);
        indent--;
      }
      case "N_PrefixExpr" -> {
        String op = image(parts[0].heirs()[1]);
        node("prefix " + (op.equals("-") ? "-." : op), node, 1);
      }
      case "N_InfixExpr" -> node("infix " + symbol(parts[1].heirs()[1]), node, 0, 2);
      case "N_PostfixExpr" -> node("postfix " + image(parts[1].heirs()[1]), node, 0);
      case "N_Times" -> every("product", node, 0);
      case "N_ConjList", "N_DisjList" -> {
        line(is(node, "ConjList") ? "list /\\" : "list \\/", node);
        indent++;
        for (TreeNode item : parts) {
          expr(item.heirs()[1]);
        }
        indent--;
      }
      case "N_IfThenElse" -> node("if", node, 1, 3, 5);
      case "N_Case" -> {
        line("case", node);
        indent++;
        for (TreeNode arm : parts) {
          if (is(arm, "OtherArm")) {
            note("other");
          } else if (is(arm, "CaseArm")) {
            expr(arm.heirs()[0]);
          } else {
            continue;
          }
          expr(arm.heirs()[2]);
        }
        indent--;
      }
      case "N_LetIn" -> {
        line("let", node);
        indent++;
        for (TreeNode unit : parts[1].heirs()) {
          unit(unit);
        }
        expr(parts[3]);
        indent--;
      }
      case "N_BoundQuant", "N_FcnConst", "N_SetOfAll" -> {
        line(is(node, "FcnConst") ? "fun" : is(node, "SetOfAll") ? "each" : quantifier(parts[0]),
            node);
        indent++;
        if (is(node, "SetOfAll")) {
          expr(parts[1]);
        }
        for (TreeNode part : parts) {
          if (is(part, "QuantBound")) {
            bound(part);
          }
        }
        if (is(node, "FcnConst")) {
          expr(parts[parts.length - 2]);
        } else if (is(node, "BoundQuant")) {
          expr(parts[parts.length - 1]);
        }
        indent--;
      }
      case "N_UnboundQuant" -> {
        line(quantifier(parts[0]), node);
        indent++;
        for (int i = 1; i < parts.length - 2; i += 2) {
          name(parts[i]);
        }
        expr(parts[parts.length - 1]);
        indent--;
      }
      case "N_UnboundOrBoundChoose" -> {
        line("choose", node);
        indent++;
        names(parts[1]);
        if (parts[2].heirs().length > 0) {
          expr(parts[2].heirs()[1]);
        }
        expr(parts[4]);
        indent--;
      }
      case "N_SetEnumerate" -> list("set", node);
      case "N_Tuple" -> list("tuple", node);
      case "N_SubsetOf" -> {
        line("filter", node);
        indent++;
        names(parts[1]);
        expr(parts[3]);
        expr(parts[5]);
        indent--;
      }
      case "N_SetOfFcns" -> node("functions", node, 1, 3);
      case "N_RcdConstructor", "N_SetOfRcds" -> {
        line(is(node, "SetOfRcds") ? "records" : "record", node);
        indent++;
        for (int i = 1; i < parts.length; i += 2) {
          name(parts[i].heirs()[0]);
          expr(parts[i].heirs()[2]);
        }
        indent--;
      }
      case "N_Except" -> {
        line("except", node);
        indent++;
        expr(parts[1]);
        for (int i = 3; i < parts.length; i += 2) {
          change(parts[i].heirs());
        }
        indent--;
      }
      case "N_FcnAppl" -> {
        // SANY lets `[e]` alone pass, and `<<a, b>>_v` below. Neither has a meaning.
        refuse(parts[0].getImage().equals("[") && kind(parts[0]).isEmpty());
        line("index", node);
        indent++;
        expr(parts[0]);
        for (int i = 2; i < parts.length; i += 2) {
          expr(parts[i]);
        }
        indent--;
      }
      case "N_RecordComponent" -> {
        line("field", node);
        indent++;
        expr(parts[0]);
        name(parts[2]);
        indent--;
      }
      case "N_ActionExpr" -> {
        refuse(parts.length != 4);
        node(parts[0].getImage().equals("[") ? "[]_" : "<<>>_", node, 1, 3);
      }
      case "N_FairnessExpr" -> node(parts[0].getImage(), node, 1, 3);
      case "N_Label" -> {
        line("label", node);
        indent++;
        TreeNode label = parts[0];
        name(is(label, "OpApplication") ? label.heirs()[0].heirs()[1] : label.heirs()[1]);
        if (is(label, "OpApplication")) {
          TreeNode[] args = label.heirs()[1].heirs();
          for (int i = 1; i < args.length; i += 2) {
            name(args[i].heirs()[1]);
          }
        }
        expr(parts[2]);
        indent--;
      }
      case "N_ParenExpr" -> node("paren", node, 1);
      default -> throw new IllegalStateException(kind(node) + " " + node.getImage());
    }
  }

  /** `\in` inside `{x \in S}` has no operator node of its own. */
  static String symbol(TreeNode node) {
    return operator(node.getImage());
  }

  static class Refused extends RuntimeException {}

  static void refuse(boolean when) {
    if (when) {
      throw new Refused();
    }
  }

  static String quantifier(TreeNode node) {
    return switch (node.getImage()) {
      case "\\forall", "∀" -> "\\A";
      case "\\exists", "∃" -> "\\E";
      default -> node.getImage();
    };
  }

  static void list(String what, TreeNode node) {
    line(what, node);
    indent++;
    for (int i = 1; i < node.heirs().length - 1; i += 2) {
      expr(node.heirs()[i]);
    }
    indent--;
  }

  static void change(TreeNode[] parts) {
    note("change");
    for (int i = 1; i < parts.length - 2; i++) {
      TreeNode[] step = parts[i].heirs();
      if (step[0].getImage().equals(".")) {
        name(step[1]);
      } else {
        note("index");
        for (int j = 1; j < step.length; j += 2) {
          expr(step[j]);
        }
      }
    }
    note("to");
    expr(parts[parts.length - 1]);
  }

  static void reference(TreeNode node) {
    TreeNode args = null;
    if (is(node, "OpApplication")) {
      args = node.heirs()[1];
      node = node.heirs()[0];
    }
    for (TreeNode element : node.heirs()[0].heirs()) {
      TreeNode[] parts = element.heirs();
      TreeNode more = parts.length == 3 ? parts[1] : null;
      part(parts[0], more);
    }
    part(node.heirs()[1], args);
  }

  static void part(TreeNode node, TreeNode args) {
    if (is(node, "OpArgs")) {
      note("!()");
      args = node;
    } else if (is(node, "StructOp")) {
      TreeNode[] number = node.heirs();
      String sign = number.length > 0 ? number[0].heirs()[0].getImage() : node.getImage();
      note("!" + sign.replace("⟨", "<<").replace("⟩", ">>"));
    } else {
      note(image(node));
    }
    if (args != null) {
      indent++;
      for (int i = 1; i < args.heirs().length; i += 2) {
        expr(args.heirs()[i]);
      }
      indent--;
    }
  }
}
