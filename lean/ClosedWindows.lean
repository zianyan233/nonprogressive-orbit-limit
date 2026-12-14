module

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac

/-!
A light closed-set convergence criterion, independent of the KMRR example.
The conclusion has exactly the measure-valued Portmanteau hypothesis. No
bundled weak topology, Bochner integration, or normal-word lemma is imported.
The upper bound applies to every closed set, not just to cylinders.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace KMRR41.Windows

variable {Y E : Type}

/-- The normalized sum of point masses; nonemptiness is needed for mass one. -/
def empirical [MeasurableSpace Y] (S : Finset ℕ) (u : ℕ → Y) : Measure Y :=
  (S.card : ℝ≥0∞)⁻¹ • (∑ n ∈ S, Measure.dirac (u n))

theorem empirical_apply [MeasurableSpace Y] (S : Finset ℕ) (u : ℕ → Y) (A : Set Y) :
    empirical S u A = (∑ n ∈ S, Measure.dirac (u n) A) / (S.card : ℝ≥0∞) := by
  rw [empirical, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    ENNReal.div_eq_inv_mul]

theorem empirical_probability [MeasurableSpace Y] {S : Finset ℕ}
    (hS : S.Nonempty) (u : ℕ → Y) : IsProbabilityMeasure (empirical S u) := by
  refine ⟨?_⟩
  have mass : (∑ n ∈ S, Measure.dirac (u n) Set.univ) = (S.card : ℝ≥0∞) := by simp
  rw [empirical_apply, mass, ENNReal.div_eq_inv_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))
    (ENNReal.natCast_ne_top _)

/-- This is condition (C), not a renamed finite-cylinder test. -/
def ClosedBound [TopologicalSpace Y] [MeasurableSpace Y]
    (P : ℕ → Measure Y) (σ : Measure Y) : Prop :=
  ∀ F : Set Y, IsClosed F → limsup (fun n => P n F) atTop ≤ σ F

variable (obs : Y → ℤ → E)

def Same (d : ℕ) (x y : Y) : Prop :=
  ∀ t : ℤ, -(d : ℤ) ≤ t → t ≤ (d : ℤ) → obs x t = obs y t

/-- Saturate F by equality of observations on [-d,d]. -/
def shell (F : Set Y) (d : ℕ) : Set Y := {x | ∃ y ∈ F, Same obs d y x}

theorem subset_shell (F : Set Y) (d : ℕ) : F ⊆ shell obs F d :=
  fun x hx => ⟨x, hx, fun _ _ _ => rfl⟩

theorem shell_antitone (F : Set Y) : Antitone (shell obs F) := by
  intro i j hij x hx
  obtain ⟨y, hy, he⟩ := hx
  exact ⟨y, hy, fun t hl hr => he t (by omega) (by omega)⟩

variable [TopologicalSpace Y]

theorem shell_clopen [TopologicalSpace E] [DiscreteTopology E]
    (hc : ∀ t, Continuous (fun x => obs x t)) (F : Set Y) (d : ℕ) :
    IsClopen (shell obs F d) := by
  let code : Y → Set.Icc (-(d : ℤ)) (d : ℤ) → E := fun x t => obs x t.val
  have hcode : Continuous code := continuous_pi fun t => hc t.val
  have eq : shell obs F d = code ⁻¹' (code '' F) := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, funext fun t => he t.val t.property.1 t.property.2⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, fun t hl hr => congrFun he ⟨t, hl, hr⟩⟩
  rw [eq]
  exact (isClopen_discrete (code '' F)).preimage hcode

/-- Matching each individual coordinate eventually suffices to converge. -/
def DetectsLimits : Prop :=
  ∀ (u : ℕ → Y) (x : Y), (∀ t : ℤ, ∀ᶠ d in atTop, obs (u d) t = obs x t) →
    Tendsto u atTop (𝓝 x)

theorem iInter_shell (hd : DetectsLimits obs) {F : Set Y} (hF : IsClosed F) :
    (⋂ d, shell obs F d) = F := by
  refine Set.Subset.antisymm ?_ (Set.subset_iInter fun d => subset_shell obs F d)
  intro x hx
  have hw : ∀ d, ∃ y ∈ F, Same obs d y x := Set.mem_iInter.mp hx
  let u : ℕ → Y := fun d => Classical.choose (hw d)
  have hu (d : ℕ) : u d ∈ F ∧ Same obs d (u d) x := Classical.choose_spec (hw d)
  refine hF.mem_of_tendsto (hd u x ?_) (Eventually.of_forall fun d => (hu d).1)
  intro t
  filter_upwards [eventually_ge_atTop t.natAbs] with d hdt
  exact (hu d).2 t (by omega) (by omega)

theorem closed_of_windows [TopologicalSpace E] [DiscreteTopology E]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hc : ∀ t, Continuous (fun x => obs x t)) (hd : DetectsLimits obs)
    (P : ℕ → Measure Y) (σ : Measure Y) [IsProbabilityMeasure σ]
    (hP : ∀ n, IsProbabilityMeasure (P n))
    (h : ∀ (d : ℕ) (A : Set Y), IsClopen A →
      (∀ x y, Same obs d x y → (x ∈ A ↔ y ∈ A)) →
      Tendsto (fun n => (P n A).toReal) atTop (𝓝 (σ A).toReal)) :
    ClosedBound P σ := by
  intro F hF
  have hcl (d : ℕ) := shell_clopen obs hc F d
  have hσ : σ F = ⨅ d, σ (shell obs F d) := calc
    σ F = σ (⋂ d, shell obs F d) := congrArg (fun A => σ A) (iInter_shell obs hd hF).symm
    _ = _ := (shell_antitone obs F).measure_iInter
      (fun d => (hcl d).isOpen.measurableSet.nullMeasurableSet) ⟨0, measure_ne_top σ _⟩
  rw [hσ]
  refine le_iInf fun d => ?_
  have ht : Tendsto (fun n => P n (shell obs F d)) atTop (𝓝 (σ (shell obs F d))) := by
    have hf (n : ℕ) : P n (shell obs F d) ≠ ∞ := by
      let : IsProbabilityMeasure (P n) := hP n
      exact measure_ne_top (P n) _
    refine (ENNReal.tendsto_toReal_iff hf (measure_ne_top σ (shell obs F d))).mp ?_
    refine h d _ (hcl d) ?_
    intro x y he
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, fun t l r => (e t l r).trans (he t l r)⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, fun t l r => (e t l r).trans (he t l r).symm⟩
  calc
    _ ≤ limsup (fun n => P n (shell obs F d)) atTop :=
      limsup_le_limsup (Eventually.of_forall fun _ => measure_mono (subset_shell obs F d))
    _ = _ := ht.limsup_eq

#print axioms KMRR41.Windows.empirical_probability
#print axioms KMRR41.Windows.closed_of_windows

end KMRR41.Windows
