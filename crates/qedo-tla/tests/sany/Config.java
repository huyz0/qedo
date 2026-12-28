import java.io.OutputStream;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Hashtable;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;
import tla2sany.parser.TLAplusParserTokenManager;
import tlc2.tool.impl.ModelConfig;
import tlc2.util.Vect;
import tlc2.value.impl.BoolValue;
import tlc2.value.impl.IntValue;
import tlc2.value.impl.ModelValue;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.Value;
import util.SimpleFilenameToStream;

/**
 * Prints what TLC reads in `.cfg` files, in the form that `examples/config.rs` prints.
 *
 * <p>Run it with `tla2tools.jar` in the class path, 1.7.4 or later.
 */
@SuppressWarnings({"rawtypes", "unchecked"})
public class Config {
  static final PrintStream OUT = new PrintStream(System.out, false, StandardCharsets.UTF_8);

  public static void main(String[] files) throws Exception {
    PrintStream quiet = new PrintStream(OutputStream.nullOutputStream());
    System.setOut(quiet);
    System.setErr(quiet);
    for (String file : files) {
      OUT.println("=== " + file);
      if (isTooNew(Files.readString(Path.of(file), StandardCharsets.ISO_8859_1))) {
        OUT.println("too new");
        continue;
      }
      // TLC counts open comments for all files together.
      Field comments = TLAplusParserTokenManager.class.getDeclaredField("bracketCount");
      comments.setAccessible(true);
      comments.setInt(null, 0);
      try {
        ModelConfig config = new ModelConfig(file, new SimpleFilenameToStream());
        config.parse();
        OUT.print(print(config));
      } catch (RuntimeException refused) {
        OUT.println("refused");
      }
    }
    OUT.flush();
  }

  /** Whether 1.7.4 runs this and the file has parts that it does not know. */
  static boolean isTooNew(String text) {
    boolean old =
        Arrays.stream(ModelConfig.class.getMethods())
            .noneMatch(method -> method.getName().equals("getAlias"));
    return old && (text.contains("ALIAS") || text.contains("POSTCONDITION"));
  }

  static String print(ModelConfig config) throws ReflectiveOperationException {
    StringBuilder out = new StringBuilder();
    name(out, "specification", config.getSpec());
    name(out, "init", config.getInit());
    name(out, "next", config.getNext());
    name(out, "view", config.getView());
    name(out, "symmetry", config.getSymmetry());
    name(out, "alias", later(config, "getAlias", ""));
    names(out, "invariant", config.getInvariants());
    names(out, "property", config.getProperties());
    names(out, "constraint", config.getConstraints());
    names(out, "action constraint", config.getActionConstraints());
    names(out, "postcondition", later(config, "getPostConditions", new Vect<>()));
    // `getCheckDeadlock` does not say if the file has it.
    Field settings = ModelConfig.class.getDeclaredField("configTbl");
    settings.setAccessible(true);
    Object deadlock = ((Map<?, ?>) settings.get(config)).get("CHECK_DEADLOCK");
    if (deadlock instanceof Boolean) {
      out.append("deadlock ").append(deadlock).append("\n");
    }
    List<String> lines = new ArrayList<>();
    constants(lines, "", config.getConstants());
    config.getModConstants().forEach((m, list) -> constants(lines, "[" + m + "] ", (Vect) list));
    definitions(lines, "", config.getOverrides());
    config
        .getModOverrides()
        .forEach((m, table) -> definitions(lines, "[" + m + "] ", (Hashtable) table));
    // The order of code points, as in Rust.
    for (String line : new TreeSet<>(lines)) {
      out.append(line).append("\n");
    }
    return out.toString();
  }

  /** What a method gives that 1.7.4 does not have. */
  static <T> T later(ModelConfig config, String method, T missing) {
    try {
      return (T) ModelConfig.class.getMethod(method).invoke(config);
    } catch (ReflectiveOperationException old) {
      return missing;
    }
  }

  static void name(StringBuilder out, String what, String name) {
    if (name != null && !name.isEmpty()) {
      out.append(what).append(" ").append(name).append("\n");
    }
  }

  static void names(StringBuilder out, String what, Vect names) {
    for (int i = 0; i < names.size(); i++) {
      name(out, what, (String) names.elementAt(i));
    }
  }

  /** Each entry is a name, its arguments and its value. */
  static void constants(List<String> lines, String module, Vect entries) {
    for (int i = 0; i < entries.size(); i++) {
      Vect entry = (Vect) entries.elementAt(i);
      List<String> args = new ArrayList<>();
      for (int j = 1; j < entry.size() - 1; j++) {
        args.add(value((Value) entry.elementAt(j)));
      }
      String name = entry.elementAt(0) + (args.isEmpty() ? "" : "(" + String.join(", ", args) + ")");
      lines.add(name + " = " + module + value((Value) entry.elementAt(entry.size() - 1)));
    }
  }

  static void definitions(List<String> lines, String module, Map<?, ?> table) {
    table.forEach((name, to) -> lines.add(name + " <- " + module + to));
  }

  static String value(Value value) {
    if (value instanceof BoolValue) {
      return "bool " + ((BoolValue) value).val;
    } else if (value instanceof IntValue) {
      return "number " + ((IntValue) value).val;
    } else if (value instanceof StringValue) {
      return "string " + ((StringValue) value).val;
    } else if (value instanceof ModelValue) {
      return "name " + ((ModelValue) value).val;
    }
    List<String> members = new ArrayList<>();
    for (Value member : ((SetEnumValue) value).elems.toArray()) {
      members.add(value(member));
    }
    return "{" + String.join(", ", members) + "}";
  }
}
