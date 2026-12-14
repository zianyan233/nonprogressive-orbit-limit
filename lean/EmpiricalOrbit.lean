module

public import Core
public import ClosedWindows
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Homeomorph.Defs

/-!
Attach the independent closed-set criterion to the actual KMRR samples.
The one-coordinate and four-coordinate empirical laws use the same intervals.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace KMRR41
open Windows

section Samples
variable {Y E : Type} [MeasurableSpace Y]

/-- This is literally the sum over phi, with no reindexing or discarded endpoints. -/
def samples (u : ℕ → Y) (N : ℕ) : Measure Y := empirical (phi N) u

theorem samples_probability (u : ℕ → Y) (N : ℕ) :
    IsProbabilityMeasure (samples u N) :=
  empirical_probability (phi_nonempty N) u

theorem samples_eval (u : ℕ → Y) (N : ℕ) (A : Set Y) (hA : MeasurableSet A) :
    (samples u N A).toReal = freq (phi N) u A := by
  classical
  have hf : ∀ i ∈ phi N, Measure.dirac (u i) A ≠ ∞ :=
    fun i _ => measure_ne_top (Measure.dirac (u i)) A
  rw [samples, empirical_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_sum hf, freq]
  refine congrArg (fun v : ℝ => v / ((phi N).card : ℝ)) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' (u i) hA]
  by_cases hi : u i ∈ A <;> simp [Set.indicator, hit, hi]

theorem samples_closed [TopologicalSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace E] [DiscreteTopology E]
    (obs : Y → ℤ → E) (hc : ∀ t, Continuous (fun y => obs y t))
    (hd : DetectsLimits obs) (u : ℕ → Y) (σ : Measure Y) [IsProbabilityMeasure σ]
    (h : ∀ (d : ℕ) (A : Set Y), IsClopen A →
      (∀ x y, Same obs d x y → (x ∈ A ↔ y ∈ A)) →
      Tendsto (fun N => freq (phi N) u A) atTop (𝓝 (σ A).toReal)) :
    ClosedBound (samples u) σ := by
  refine closed_of_windows obs hc hd (samples u) σ (samples_probability u) ?_
  intro d A hA hread
  apply (h d A hA hread).congr'
  exact Eventually.of_forall fun N => (samples_eval u N A hA.isOpen.measurableSet).symm
end Samples

/-- Make the time-one homeomorphism and its entire arithmetic orbit explicit. -/
def leftShift : X ≃ₜ X where
  toFun := fun x => shift x 1
  invFun := fun x t => x (t - 1)
  left_inv := by
    intro x
    funext t
    simp [shift]
  right_inv := by
    intro x
    funext t
    simp [shift]
  continuous_toFun := shift_continuous 1
  continuous_invFun := continuous_pi fun t => continuous_apply (t - 1)

def orbit (a : X) (n : ℕ) : X := (leftShift : X → X)^[n] a

theorem orbit_eq_shift (a : X) : orbit a = shift a := by
  funext n
  unfold orbit
  induction n with
  | zero =>
    change a = shift a 0
    funext t
    simp [shift]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change shift (shift a n) 1 = shift a n.succ
    funext t
    change a ((t + ((1 : ℕ) : ℤ)) + (n : ℤ)) = a (t + (n.succ : ℤ))
    exact congrArg a (by omega)

def iteratedRaw (a : X) (n : ℕ) : Quad :=
  (a, orbit a n, orbit a (2*n), orbit a (3*n))

theorem iteratedRaw_eq_raw (a : X) : iteratedRaw a = raw a := by
  funext n
  simp only [iteratedRaw, raw, orbit_eq_shift]

def four (q : Quad) (s : ℤ) : Bool × Bool × Bool × Bool :=
  (q.1 s, q.2.1 s, q.2.2.1 s, q.2.2.2 s)

theorem four_eq (q r : Quad) (s : ℤ) : four q s = four r s ↔ agreeAt q r s := by
  simp only [four, agreeAt, Prod.mk.injEq]

theorem four_continuous (s : ℤ) : Continuous (fun q => four q s) := by
  have h₀ : Continuous (fun q : Quad => q.1 s) := (continuous_apply s).comp continuous_fst
  have h₁ : Continuous (fun q : Quad => q.2.1 s) :=
    (continuous_apply s).comp (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun q : Quad => q.2.2.1 s) :=
    (continuous_apply s).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h₃ : Continuous (fun q : Quad => q.2.2.2 s) :=
    (continuous_apply s).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact h₀.prodMk (h₁.prodMk (h₂.prodMk h₃))

theorem four_detects : DetectsLimits four := by
  intro u q h
  have he (s : ℤ) : ∀ᶠ d in atTop, agreeAt (u d) q s :=
    (h s).mono fun d hd => (four_eq (u d) q s).mp hd
  have h₀ : Tendsto (fun d => (u d).1) atTop (𝓝 q.1) :=
    tendsto_pi_nhds.mpr fun s => tendsto_nhds_of_eventually_eq
      ((he s).mono fun _ e => e.1)
  have h₁ : Tendsto (fun d => (u d).2.1) atTop (𝓝 q.2.1) :=
    tendsto_pi_nhds.mpr fun s => tendsto_nhds_of_eventually_eq
      ((he s).mono fun _ e => e.2.1)
  have h₂ : Tendsto (fun d => (u d).2.2.1) atTop (𝓝 q.2.2.1) :=
    tendsto_pi_nhds.mpr fun s => tendsto_nhds_of_eventually_eq
      ((he s).mono fun _ e => e.2.2.1)
  have h₃ : Tendsto (fun d => (u d).2.2.2) atTop (𝓝 q.2.2.2) :=
    tendsto_pi_nhds.mpr fun s => tendsto_nhds_of_eventually_eq
      ((he s).mono fun _ e => e.2.2.2)
  exact h₀.prodMk_nhds (h₁.prodMk_nhds (h₂.prodMk_nhds h₃))

/-- The literal four-coordinate orbit average satisfies Portmanteau (C). -/
theorem joint_closed (a : X) (σ : Measure Quad) [IsProbabilityMeasure σ]
    (hj : jointLimit a σ) : ClosedBound (samples (raw a)) σ := by
  refine samples_closed four four_continuous four_detects (raw a) σ ?_
  intro d A hc hread
  refine hj d A hc ?_
  intro q q' he
  exact hread q q' fun t hl hr => (four_eq q q' t).mpr (he t hl hr)

theorem phi_closed (a : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hg : phiGeneric a μ) : ClosedBound (samples (shift a)) μ := by
  have ht : DetectsLimits (fun x : X => x) :=
    fun _ _ h => tendsto_pi_nhds.mpr fun s => tendsto_nhds_of_eventually_eq (h s)
  exact samples_closed (fun x : X => x) (fun s => continuous_apply s) ht (shift a) μ hg

theorem raw_closed_counterexample (b : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hb : sourceGeneric b μ) (hp : 0 < μ (gate false)) :
    ClosedBound (samples (orbit (paint b))) μ ∧
    ClosedBound (samples (iteratedRaw (paint b))) (law (paint b) μ) ∧
    0 < law (paint b) μ B ∧ (∀ r : ℕ, law (paint b) μ (B ∩ C r) = 0) ∧
    ¬ progressive (law (paint b) μ) := by
  rw [orbit_eq_shift, iteratedRaw_eq_raw]
  let : IsProbabilityMeasure (law (paint b) μ) := law_probability (paint b) μ
  obtain ⟨hg, hj, hw⟩ := raw_counterexample_core b μ hb hp
  exact ⟨phi_closed _ _ hg, joint_closed _ _ hj, hw⟩

#print axioms KMRR41.samples_eval
#print axioms KMRR41.raw_closed_counterexample

end KMRR41
