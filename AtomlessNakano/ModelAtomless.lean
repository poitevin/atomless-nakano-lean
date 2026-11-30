import AtomlessNakano.ModelFragmentationWitnesses
import AtomlessNakano.ModelGlobalNakano

/-! Atomlessness of the representing measure in `lem:direct-atomless`. -/

namespace AtomlessNakano

open Set MeasureTheory GurarijBanachLattice
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (theory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance modelAtomlessBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance modelAtomlessOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

set_option maxHeartbeats 800000 in
/-- The modular indicator measure on each principal band is atomless. -/
theorem modelPrincipalBandNakano_atomless (u : E) (hu : 0 ≤ u) :
    @IsAtomlessMeasure _ (modelPrincipalBandNakanoRepresentation hM u hu).coordinates.measurable
      (modelPrincipalBandNakanoRepresentation hM u hu).measure := by
  letI := (principalBandSublattice u hu).spaceRealBanachLattice
  let R := modelPrincipalBandNakanoRepresentation hM u hu
  letI := R.coordinates.measurable
  letI : IsFiniteMeasure R.measure := R.finite
  change IsAtomlessMeasure R.measure
  intro s hs hspos _
  let x : E := (R.coordinates.indicator hs).1
  have hm {a : Set R.coordinates.carrier} (ha : MeasurableSet a) :
      R.measure.real a = modelModular hM (R.coordinates.indicator ha).1 := by
    exact indicatorMeasure_real R.coordinates (modelPrincipalBandScalingModular hM u hu).toIndicatorModular
      (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu) ha
  let mass := modelModular hM x
  have hmass : 0 < mass := by simpa only [hm hs, mass, x] using hspos
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp
    ((continuous_modelModular hM).continuousAt (x := (0 : E))) (mass / 4) (by positivity)
  let η := min (δ / 56) (mass / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨e, hsum, hclip, hcomp, hbalance⟩ :=
    model_exists_balanced_fragments hM x (R.coordinates.indicator_nonneg hs) hmass hη
  obtain ⟨p, hp, hpdisj, hcover, hcorr⟩ :=
    exists_principalBand_indicator_partition_of_decomposition hu R.coordinates (by decide : 0 < 2)
      hs e hsum hclip hcomp
  have hpos (i : Fin 2) : 0 < R.measure.real (p i) := by
    rw [hm (hp i)]
    apply lt_of_le_of_ne (modelModular_nonneg hM _)
    intro hzero
    have hz := (modelModular_eq_zero_iff hM _).mp hzero.symm
    have hnorm := (hcorr i).1
    rw [hz, sub_zero] at hnorm
    have hdist : dist (e i) (0 : E) < δ := by
      rw [dist_zero_right]
      have hηδ : η ≤ δ / 56 := min_le_left _ _
      norm_num at hnorm
      linarith
    have hsml := hsmall hdist
    rw [Real.dist_eq, modelModular_zero hM, sub_zero,
      abs_of_nonneg (modelModular_nonneg hM _)] at hsml
    have hlower := (abs_lt.mp (hbalance i)).1
    have hηmass : η ≤ mass / 4 := min_le_right _ _
    change -η < modelModular hM (e i) - mass / 2 at hlower
    linarith
  have hpcover : p 0 ∪ p 1 = s := by
    rw [← hcover]
    ext ω
    constructor
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
  have hpd := hpdisj (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨p 0, hp 0, hpcover ▸ subset_union_left, hpos 0, ?_⟩
  rw [← hpcover, measureReal_union hpd (hp 1)]
  linarith [hpos 1]

set_option maxHeartbeats 800000 in
/-- The strictly localizable representing measure of a complete model is atomless. -/
theorem modelGlobalNakano_atomless :
    @IsAtomlessMeasure _ (modelGlobalNakanoRepresentation hM).measurable
      (modelGlobalNakanoRepresentation hM).measure := by
  let C := maximalPrincipalBandCover E
  let R (i : C.Index) := modelPrincipalBandNakanoRepresentation hM (C.generator i) (C.nonneg i)
  letI (i : C.Index) : MeasurableSpace (R i).coordinates.carrier := (R i).coordinates.measurable
  change IsAtomlessMeasure (SigmaMeasure.measure (fun i => (R i).measure))
  exact SigmaMeasure.isAtomlessMeasure _ fun i =>
    modelPrincipalBandNakano_atomless hM (C.generator i) (C.nonneg i)

end
end AtomlessNakano
