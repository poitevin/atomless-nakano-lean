import AtomlessNakano
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Run with 'lake env lean tools/Check.lean' after building the library. -/

open AtomlessNakano Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal

-- Unfold the theory into the clauses and the six choices of tolerances in §5.
example (L : LanguageParameters) (K : WeightedDefect.ExponentInterval) :
    AtomlessNakano.theory L K =
      sigmaBL L ∪ modularZeroTheory L ∪ faithfulnessTheory L K ∪ convexityTheory L ∪
      scalingWindowTheory L K ∪ deltaTwoTheory L ∪
      monotonicityTheory L (standardMonotonicityGuardSchedule L) ∪
      disjointAdditivityTheory L (standardDisjointAdditivityGuardSchedule L) ∪
      luxemburgGaugeTheory L (standardLuxemburgGuardSchedule L) ∪
      fragmentationTheory L standardFragmentationGuardSchedule ∪
      windowPinningTheory L K ∪ logConvexityTheory L standardLogConvexityGuardSchedule ∪
      partitionTheory L K (standardPartitionGuardSchedule L K) := rfl

example (L : LanguageParameters) (K : WeightedDefect.ExponentInterval) :
    Set.Countable (AtomlessNakano.theory L K) := theory_countable L K

-- Theorem 11.1, including the bound and completeness hypotheses.
universe v
example {L : LanguageParameters} {K : WeightedDefect.ExponentInterval}
    (h : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞))
    (M : ContinuousLogic.Structure.{0, 0, 0, v} (nakanoSignature L))
    [∀ n, CompleteSpace (M.Carrier n)] :
    ContinuousLogic.Theory.Models (AtomlessNakano.theory L K) M.toPrestructure ↔
      HasAtomlessNakanoPresentation L K M :=
  models_iff_hasAtomlessNakanoPresentation h M

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `Mathlib then
    throwError "Imported the umbrella Mathlib module"
  for decl in [``AtomlessNakano.theory_countable,
      ``AtomlessNakano.models_iff_hasAtomlessNakanoPresentation] do
    let (_, deps) := ((CollectAxioms.collect decl).run env).run {}
    for ax in deps.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"{decl} uses {deps.axioms}"
