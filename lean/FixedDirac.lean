module

public import DirectTopology
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Dirac

/-!
Explicit k = 3 point-mass instance of the question after (4.1).
The ambient space is the whole bilateral shift. The starting point need
not be in the support; the measure is carried by its forward orbit closure.
No fair Bernoulli or full-support claim is made here.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace KMRR41.FixedDirac
open KMRR41.Direct

def z : X := fun _ => false
abbrev a : X := paint z
abbrev μ : Measure X := Measure.dirac z

/-- The product topology, not a new topology defined from the samples. -/
theorem space :
    CompactSpace X ∧ BorelSpace X ∧ TopologicalSpace.IsCompletelyMetrizableSpace X :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem gate_mass : μ (gate false) = 1 :=
  Measure.dirac_apply_of_mem (show z ∈ gate false from rfl)

/-- No premise on an externally supplied generic point. -/
theorem fixed_source : sourceGeneric z μ := by
  intro _ U _ _
  have he : hit U z = (μ U).toReal := by
    unfold hit
    rw [Measure.dirac_apply]
    by_cases h : z ∈ U
    · rw [if_pos h, Set.indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one]
    · rw [if_neg h, Set.indicator_of_notMem h, ENNReal.toReal_zero]
  refine tendsto_nhds_of_eventually_eq (Eventually.of_forall fun N => ?_)
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  unfold freq
  change (∑ _i ∈ Finset.range (N+1), hit U z) / ((Finset.range (N+1)).card : ℝ) =
    (μ U).toReal
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, he]
  exact (div_eq_iff hn).mpr (mul_comm _ _)

theorem fixed (r : ℕ) : (leftShift : X → X)^[r] z = z := by
  calc
    _ = shift z r := congrFun (orbit_eq_shift z) r
    _ = z := rfl

theorem preserves : MeasurePreserving (leftShift : X → X) μ μ := by
  have hm : Measurable (leftShift : X → X) := leftShift.continuous.measurable
  refine ⟨hm, ?_⟩
  exact Measure.map_dirac' hm z

/-- Stronger than the invariant Borel set criterion on p. 5. -/
theorem zero_one (U : Set X) : μ U = 0 ∨ μ U = 1 :=
  Measure.dirac_apply_eq_zero_or_one

/-- Simultaneous proof for correlation sets and for product rectangles. -/
theorem atomic_rect {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y : Y) (S : Set Y) (U V : Set X) (h : y ∈ S ↔ z ∈ U ∧ z ∈ V) :
    Measure.dirac y S = μ U * μ V := by
  rw [Measure.dirac_apply y S, Measure.dirac_apply z U, Measure.dirac_apply z V]
  by_cases hu : z ∈ U
  · by_cases hv : z ∈ V
    · simp only [Set.indicator_of_mem (h.mpr ⟨hu, hv⟩), Set.indicator_of_mem hu,
        Set.indicator_of_mem hv, Pi.one_apply, one_mul]
    · have hs : y ∉ S := fun hy => hv (h.mp hy).2
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hv, mul_zero]
  · have hs : y ∉ S := fun hy => hu (h.mp hy).1
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hu, zero_mul]

theorem exact_mix (U V : Set X) (r : ℕ) :
    μ (U ∩ ((leftShift : X → X)^[r] ⁻¹' V)) = μ U * μ V := by
  refine atomic_rect z _ _ _ ?_
  rw [Set.mem_inter_iff, Set.mem_preimage, fixed]

theorem strong_mix (U V : Set X) :
    Tendsto (fun r : ℕ => μ (U ∩ ((leftShift : X → X)^[r] ⁻¹' V)))
      atTop (𝓝 (μ U * μ V)) :=
  tendsto_nhds_of_eventually_eq (Eventually.of_forall (exact_mix U V))

/-- Characterize the independent square by its rectangle masses. -/
def Square (ρ : Measure (X × X)) : Prop :=
  ∀ U V : Set X, MeasurableSet U → MeasurableSet V →
    ρ (U ×ˢ V) = μ U * μ V

theorem square_exists : Square (Measure.dirac (z, z)) :=
  fun U V _ _ => atomic_rect (z, z) (U ×ˢ V) U V Iff.rfl

theorem square_unique (ρ : Measure (X × X)) [IsProbabilityMeasure ρ] (hr : Square ρ) :
    ρ = Measure.dirac (z, z) := by
  have hs := hr {z} {z} (measurableSet_singleton z) (measurableSet_singleton z)
  rw [Set.singleton_prod_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton z),
    one_mul] at hs
  refine Measure.ext fun A hA => ?_
  by_cases h : (z, z) ∈ A
  · rw [Measure.dirac_apply_of_mem h]
    exact one_le_prob_iff.mp (hs.ge.trans (measure_mono (Set.singleton_subset_iff.mpr h)))
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem h]
    have ht : A ⊆ ({(z, z)} : Set (X × X))ᶜ := by
      intro x hx he
      exact h ((Set.mem_singleton_iff.mp he) ▸ hx)
    exact measure_mono_null ht ((prob_compl_eq_zero_iff (measurableSet_singleton _)).mpr hs)

/-- The diagonal action on the independent square is measure preserving
and every set there (not only an invariant Borel set) has mass zero or one. -/
theorem square_ergodic (ρ : Measure (X × X)) [IsProbabilityMeasure ρ] (hr : Square ρ) :
    MeasurePreserving (Prod.map (leftShift : X → X) (leftShift : X → X)) ρ ρ ∧
    ∀ A : Set (X × X), ρ A = 0 ∨ ρ A = 1 := by
  rw [square_unique ρ hr]
  have hm := preserves.measurable.prodMap preserves.measurable
  exact ⟨⟨hm, Measure.map_dirac' hm (z, z)⟩, fun _ => Measure.dirac_apply_eq_zero_or_one⟩

theorem independent_square :
    ∃ ρ : Measure (X × X), IsProbabilityMeasure ρ ∧ Square ρ ∧
      MeasurePreserving (Prod.map (leftShift : X → X) (leftShift : X → X)) ρ ρ ∧
      ∀ A : Set (X × X), ρ A = 0 ∨ ρ A = 1 :=
  ⟨Measure.dirac (z, z), inferInstance, square_exists, square_ergodic _ square_exists⟩

/-- The support requirement on the forward orbit closure holds even using
strictly positive iterates. -/
theorem approaches : Tendsto (fun N => orbit a (start N)) atTop (𝓝 z) := by
  rw [orbit_eq_shift]
  refine tendsto_pi_nhds.mpr fun t => tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop t.toNat, eventually_ge_atTop (-t).toNat] with N h₁ h₂
  have hl : -m N ≤ t := by
    have hh := Int.self_le_toNat (-t)
    unfold m
    omega
  have hr : t ≤ m N := by
    have hh := Int.self_le_toNat t
    unfold m
    omega
  exact (transport z N 0 (Nat.succ_pos N) t hl hr).2.1

theorem forward_full : μ (closure (orbit a '' Set.Ioi 0)) = 1 := by
  apply Measure.dirac_apply_of_mem
  apply mem_closure_of_tendsto approaches
  refine Eventually.of_forall fun N => ⟨start N, ?_, rfl⟩
  exact pow_pos (by decide : 0 < (10 : ℕ)) (N+1)

/-- In contrast, a itself has an open neighbourhood of zero mass. -/
theorem outside : ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ μ U = 0 := by
  let U : Set X := {x | x (3 * H 0) = true}
  have hc : IsClopen U :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (3 * H 0))
  refine ⟨U, hc.isOpen, ?_, ?_⟩
  · exact one_three z 0 (3 * H 0) (by have h := m_pos 0; omega)
  · have hn : z ∉ U := by
      change ¬ false = true
      decide
    rw [Measure.dirac_apply, Set.indicator_of_notMem hn]

theorem limit_dirac : law a μ = Measure.dirac (a, z, z, (fun _ => true)) :=
  Measure.map_dirac' (model_continuous a).measurable z

/-- Unconditional Dirac instance, not a fair or full-support measure. -/
theorem explicit_k_three :
    CompactSpace X ∧ BorelSpace X ∧ TopologicalSpace.IsCompletelyMetrizableSpace X ∧
    IsProbabilityMeasure μ ∧
    MeasurePreserving (leftShift : X → X) μ μ ∧
    (∀ U : Set X, μ U = 0 ∨ μ U = 1) ∧
    (∀ U V : Set X, Tendsto (fun r : ℕ => μ (U ∩ ((leftShift : X → X)^[r] ⁻¹' V)))
      atTop (𝓝 (μ U * μ V))) ∧
    (∀ N, (phi N).Nonempty ∧ ∀ n ∈ phi N, 0 < n) ∧
    Tendsto (fun N : ℕ => (((phi N).image Nat.succ ∩ phi N).card : ℝ) / (phi N).card)
      atTop (𝓝 1) ∧
    Tendsto (probSamples (orbit a)) atTop
      (@nhds _ (weakTopology X) ⟨μ, inferInstance⟩) ∧
    Tendsto (probSamples (iteratedRaw a)) atTop
      (@nhds _ (weakTopology Quad) ⟨law a μ, law_probability a μ⟩) ∧
    law a μ B = 1 ∧ (∀ r : ℕ, law a μ (B ∩ C r) = 0) ∧ ¬ progressive (law a μ) := by
  have hp : 0 < μ (gate false) := by rw [gate_mass]; exact zero_lt_one
  obtain ⟨ha, hj, _, hc, hbad⟩ := raw_initial_counterexample z μ fixed_source hp
  exact ⟨space.1, space.2.1, space.2.2, inferInstance, preserves, zero_one, strong_mix,
    fun N => ⟨phi_nonempty N, fun _ hn => phi_positive hn⟩, folner, ha, hj,
    (positive_box_identity a μ).trans gate_mass, hc, hbad⟩

#print axioms KMRR41.FixedDirac.independent_square
#print axioms KMRR41.FixedDirac.forward_full
#print axioms KMRR41.FixedDirac.outside
#print axioms KMRR41.FixedDirac.limit_dirac
#print axioms KMRR41.FixedDirac.explicit_k_three

end KMRR41.FixedDirac
