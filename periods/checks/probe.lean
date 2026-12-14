import Lean.Elab.Print
import Lean.Elab.Command
import Lean.Elab.BuiltinCommand
import Lean.Util.CollectAxioms
open Lean Elab Command
#check mkCIdent
#check mkIdent
#check elabCommand
#check Elab.Command.elabPrintAxioms
#check Environment.getModuleIdxFor?
#check EnvironmentHeader.moduleNames
#check EnvironmentHeader.moduleData
#check ConstantInfo.isTheorem
#check Name.lt
#check Name.isPrefixOf
#check Lean.Elab.Command.runTermElabM
run_cmd do
  let n := ``Lean.collectAxioms
  let id := mkCIdent n
  elabCommand (← `(#print axioms $id))
