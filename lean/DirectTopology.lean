module

public import DirectBC

/-! The weak topology here is the initial topology of the
bounded continuous test integrals. It does not import Mathlib's weak dual API. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace KMRR41.Direct

abbrev Prob (Y : Type) [MeasurableSpace Y] :=
  {ν : Measure Y // IsProbabilityMeasure ν}

abbrev Test (Y : Type) [TopologicalSpace Y] :=
  {f : Y → ℝ // Continuous f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M}

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]

def evaluate (ν : Prob Y) (f : Test Y) : ℝ := signed ν.val f.val

@[instance_reducible]
def weakTopology (Z : Type) [MeasurableSpace Z] [TopologicalSpace Z] :
    TopologicalSpace (Prob Z) :=
  TopologicalSpace.induced (evaluate (Y := Z)) inferInstance

theorem weak_iff (P : ℕ → Prob Y) (σ : Prob Y) :
    Tendsto P atTop (@nhds _ (weakTopology Y) σ) ↔
    WeakTests (fun n => (P n).val) σ.val := by
  unfold weakTopology
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  constructor
  · intro h f hf hb
    exact h ⟨f, hf, hb⟩
  · intro h f
    exact h f.val f.property.1 f.property.2

def probSamples (u : ℕ → Y) (n : ℕ) : Prob Y :=
  ⟨samples u n, samples_probability u n⟩

theorem raw_initial_counterexample (b : X) (μ : Measure X) [hμ : IsProbabilityMeasure μ]
    (hb : sourceGeneric b μ) (hp : 0 < μ (gate false)) :
    Tendsto (probSamples (orbit (paint b))) atTop
      (@nhds _ (weakTopology X) ⟨μ, hμ⟩) ∧
    Tendsto (probSamples (iteratedRaw (paint b))) atTop
      (@nhds _ (weakTopology Quad) ⟨law (paint b) μ, law_probability (paint b) μ⟩) ∧
    0 < law (paint b) μ B ∧ (∀ r : ℕ, law (paint b) μ (B ∩ C r) = 0) ∧
    ¬ progressive (law (paint b) μ) := by
  obtain ⟨h1, h2, hw⟩ := raw_integral_counterexample b μ hb hp
  refine ⟨?_, ?_, hw⟩
  · exact (weak_iff _ _).mpr h1
  · exact (weak_iff _ _).mpr h2

#print axioms KMRR41.Direct.weak_iff
#print axioms KMRR41.Direct.raw_initial_counterexample

end KMRR41.Direct
