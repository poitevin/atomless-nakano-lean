import Nakano.ContinuousLogic.PartitionModelTheory

/-! The seven-fragment theory from Definition `def:full-theory`, with the
guard schedules proved for the canonical finite models in the Nakano library. -/

namespace AtomlessNakano

open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory

/-- The manuscript's scheduled theory in the normalized many-ball language. -/
def theory (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval) :=
  sigmaNakanoScheduledCore parameters interval
    (standardMonotonicityGuardSchedule parameters)
    (standardDisjointAdditivityGuardSchedule parameters)
    (standardLuxemburgGuardSchedule parameters)
    standardFragmentationGuardSchedule
    standardLogConvexityGuardSchedule
    (standardPartitionGuardSchedule parameters interval)

/-- The scheduled theory is countable. -/
theorem theory_countable (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) : Set.Countable (theory parameters interval) :=
  sigmaNakanoScheduledCore_countable parameters interval
    (standardMonotonicityGuardSchedule parameters)
    (standardDisjointAdditivityGuardSchedule parameters)
    (standardLuxemburgGuardSchedule parameters)
    standardFragmentationGuardSchedule
    standardLogConvexityGuardSchedule
    (standardPartitionGuardSchedule parameters interval)

end AtomlessNakano
