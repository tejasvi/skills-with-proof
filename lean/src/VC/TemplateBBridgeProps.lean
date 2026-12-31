/-
VC.TemplateBBridgeProps: the two propositions of Template B's assembly, `TB.EvalUnitsB` and `TB.WriterUnitsB` (VC.TemplateBJobs),
proved by the bridges of VC.TemplateBBridge (`TBB.evaluate_units255_ofConst`, `TBB.writer_unitsAt255`).
-/
import VC.TemplateBJobs
import VC.TemplateBBridge

namespace VC

namespace TBB

/-- the bf16 bridge for the units of one evaluation of a constant table with values in [0, 256) (Template B) -/
theorem evalUnitsB_ok : TB.EvalUnitsB := evalUnitsB_holds

/-- the writer's units for a form of value at most 255 (Template B) -/
theorem writerUnitsB_ok : TB.WriterUnitsB := writerUnitsB_holds

end TBB

end VC
