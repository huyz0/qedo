import java.io.OutputStream;
import java.io.PrintStream;
import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.OpDefNode;
import util.SimpleFilenameToStream;

/** Prints for each module the level of its definition `R`, or `-` if SANY refuses the module. */
public class Levels {
  public static void main(String[] args) throws Exception {
    PrintStream out = System.out;
    PrintStream quiet = new PrintStream(OutputStream.nullOutputStream());
    System.setOut(quiet);
    System.setErr(quiet);
    for (String file : args) {
      SpecObj spec = new SpecObj(file, new SimpleFilenameToStream());
      SANY.frontEndMain(spec, file, quiet);
      String level = "?";
      if (spec.getSemanticErrors() != null && spec.getSemanticErrors().isFailure()) {
        level = spec.getSemanticErrors().toString().contains("evel") ? "-" : "?";
      } else if (spec.getRootModule() != null) {
        for (OpDefNode def : spec.getRootModule().getOpDefs()) {
          if (def.getName().toString().equals("R")) {
            level = String.valueOf(def.getLevel());
          }
        }
      }
      out.println(level);
    }
  }
}
