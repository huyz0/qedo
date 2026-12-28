import java.io.OutputStream;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.AssumeNode;
import tla2sany.semantic.AtNode;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.InstanceNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpArgNode;
import tla2sany.semantic.OpDeclNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.Subst;
import tla2sany.semantic.SubstInNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.semantic.TheoremNode;
import tla2sany.semantic.ThmOrAssumpDefNode;
import tla2sany.st.Location;
import util.SimpleFilenameToStream;

/**
 * Prints what SANY finds for each name in the modules that a root module uses, in the form that
 * `examples/names.rs` prints: `Names FOLDER FILE …`, where FOLDER has more modules.
 *
 * <p>Each line is a use, where its expression starts, and the declaration or definition it means.
 * Names of the language, parts of definitions (`Inv!2`), proofs and standard modules are left out.
 */
public class Names {
  static final PrintStream OUT = new PrintStream(System.out, false, StandardCharsets.UTF_8);
  static final Map<String, String> NAMES = new HashMap<>();
  static final Set<String> STANDARD =
      Set.of(
          "Naturals", "Integers", "Reals", "Sequences", "FiniteSets", "Bags", "TLC", "TLAPS");
  static final TreeSet<String> LINES = new TreeSet<>();
  static final IdentityHashMap<SemanticNode, Boolean> SEEN = new IdentityHashMap<>();

  public static void main(String[] args) throws Exception {
    NAMES.put("\\leq", "<=");
    NAMES.put("\\geq", ">=");
    PrintStream quiet = new PrintStream(OutputStream.nullOutputStream());
    System.setOut(quiet);
    System.setErr(quiet);
    for (int i = 1; i < args.length; i++) {
      OUT.println("=== " + args[i]);
      LINES.clear();
      SEEN.clear();
      try {
        Path path = Path.of(args[i]).toAbsolutePath();
        String[] folders = {path.getParent().toString(), args[0]};
        SpecObj spec = new SpecObj(path.toString(), new SimpleFilenameToStream(folders));
        SANY.frontEndMain(spec, path.toString(), quiet);
        if (spec.getRootModule() == null || !errorFree(spec)) {
          OUT.println("refused");
          continue;
        }
        for (ModuleNode module : spec.getExternalModuleTable().getModuleNodes()) {
          module(module);
        }
        LINES.forEach(OUT::println);
      } catch (Exception refused) {
        OUT.println("refused");
      }
    }
    OUT.flush();
  }

  static boolean errorFree(SpecObj spec) {
    // The error level of 1.7.4 also counts warnings.
    return spec.getParseErrors().isSuccess() && spec.getSemanticErrors().isSuccess();
  }

  static boolean isStandard(String module) {
    return STANDARD.contains(module) || module.endsWith("Theorems") || module.endsWith("Induction");
  }

  static void module(ModuleNode module) throws ReflectiveOperationException {
    for (OpDefNode def : module.getOpDefs()) {
      definition(def);
    }
    for (InstanceNode instance : module.getInstances()) {
      instance(instance);
    }
    for (AssumeNode assume : module.getAssumptions()) {
      walk(assume.getAssume());
    }
    for (TheoremNode theorem : module.getTheorems()) {
      if (!(theorem.getTheorem() instanceof tla2sany.semantic.AssumeProveNode)) {
        walk(theorem.getTheorem());
      }
    }
    for (ModuleNode inner : module.getInnerModules()) {
      module(inner);
    }
  }

  static void definition(OpDefNode def) throws ReflectiveOperationException {
    // The copies that an `INSTANCE` makes have their body from elsewhere.
    if (def.getKind() == ASTConstants.UserDefinedOpKind && def.getSource() == def) {
      walk(def.getBody());
    }
  }

  static void instance(InstanceNode instance) throws ReflectiveOperationException {
    Field field = InstanceNode.class.getDeclaredField("substs");
    field.setAccessible(true);
    for (Subst subst : (Subst[]) field.get(instance)) {
      ExprOrOpArgNode value = subst.getExpr();
      String to =
          value instanceof OpApplNode
              ? target(((OpApplNode) value).getOperator())
              : value instanceof OpArgNode ? target(((OpArgNode) value).getOp()) : null;
      Location at = instance.getLocation();
      line(at.source(), at.beginLine() + " with " + subst.getOp().getName() + " <- " + to);
      if (!subst.isImplicit()) {
        walk(value);
      }
    }
  }

  static void walk(SemanticNode node) throws ReflectiveOperationException {
    if (node == null || node instanceof SubstInNode || SEEN.put(node, true) != null) {
      return;
    }
    if (node instanceof OpApplNode) {
      use(node, ((OpApplNode) node).getOperator());
    } else if (node instanceof OpArgNode) {
      SymbolNode op = ((OpArgNode) node).getOp();
      if (op instanceof OpDefNode && op.getName().toString().equals("LAMBDA")) {
        walk(((OpDefNode) op).getBody());
      } else {
        use(node, op);
      }
    } else if (node instanceof AtNode) {
      // The new value of an `EXCEPT` that `@` belongs to. SANY does not know where `@` itself is.
      SemanticNode value = ((AtNode) node).getExceptComponentRef().getArgs()[1];
      if (!(value instanceof AtNode)) {
        Location at = value.getLocation();
        line(at.source(), "@ of " + at.beginLine() + ":" + at.beginColumn());
      }
      return;
    } else if (node instanceof LetInNode) {
      for (OpDefNode def : ((LetInNode) node).getLets()) {
        definition(def);
      }
      for (SemanticNode child : node.getChildren()) {
        if (child instanceof InstanceNode) {
          instance((InstanceNode) child);
        }
      }
      walk(((LetInNode) node).getBody());
      return;
    } else if (node instanceof OpDefNode) {
      return;
    }
    SemanticNode[] children = node.getChildren();
    if (children != null) {
      for (SemanticNode child : children) {
        walk(child);
      }
    }
  }

  static void use(SemanticNode node, SymbolNode symbol) {
    String to = target(symbol);
    if (to != null) {
      Location at = node.getLocation();
      line(at.source(), at.beginLine() + ":" + at.beginColumn() + " " + to);
    }
  }

  static void line(String module, String text) {
    if (!isStandard(module)) {
      LINES.add(module + " " + text);
    }
  }

  /** What a name means, or null for the language's own names. */
  static String target(SymbolNode symbol) {
    if (symbol instanceof OpDeclNode || symbol instanceof FormalParamNode) {
      Location at = symbol.getLocation();
      return symbol.getName() + " -> " + at.source() + " " + at.beginLine();
    }
    if (symbol instanceof ThmOrAssumpDefNode) {
      SymbolNode source = (SymbolNode) ((ThmOrAssumpDefNode) symbol).getSource();
      Location at = source.getLocation();
      String copy = source == symbol ? "" : " copy";
      return name(symbol) + " -> " + at.source() + " " + at.beginLine() + copy;
    }
    if (symbol.getName().toString().equals("LAMBDA")) {
      return null;
    }
    OpDefNode def = (OpDefNode) symbol;
    if (def.getKind() != ASTConstants.UserDefinedOpKind) {
      return null;
    }
    String copy = def.getSource() == def ? "" : " copy";
    OpDefNode source = def.getSource();
    String module = source.getOriginallyDefinedInModuleNode().getName().toString();
    if (isStandard(module)) {
      return name(symbol) + " -> " + module + copy;
    }
    Location at = source.getLocation();
    return name(symbol) + " -> " + at.source() + " " + at.beginLine() + copy;
  }

  /** The name with its instances, such as `I!J!F`. */
  static String name(SymbolNode symbol) {
    String name = symbol.getName().toString();
    int at = name.lastIndexOf('!') + 1;
    String last = name.substring(at);
    return name.substring(0, at) + NAMES.getOrDefault(last, last);
  }
}
