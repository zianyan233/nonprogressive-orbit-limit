module

public import EmpiricalOrbit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! From closed-set upper bounds to bounded continuous test integrals.
No use of ProbabilityMeasure, Bochner, Portmanteau, or any new hypothesis. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace KMRR41.Direct
open Windows

variable {Y : Type} [MeasurableSpace Y]

def D (f : Y → ℝ) (d : ℝ) : Y → ℝ := fun x => f x - d

def L (ν : Measure Y) (f : Y → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) ∂ν

def J (ν : Measure Y) (f : Y → ℝ) : ℝ := (L ν f).toReal

def signed (ν : Measure Y) (f : Y → ℝ) : ℝ :=
  J ν f - J ν (fun x => - f x)

theorem J_nn (ν : Measure Y) (f : Y → ℝ) : 0 ≤ J ν f :=
  ENNReal.toReal_nonneg

theorem L_le (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → ℝ)
    {M : ℝ} (hm : ∀ x, f x ≤ M) : L ν f ≤ ENNReal.ofReal M := by
  calc
    L ν f ≤ ∫⁻ _x, ENNReal.ofReal M ∂ν :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hm x)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem L_finite (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → ℝ)
    {M : ℝ} (hm : ∀ x, f x ≤ M) : L ν f ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (L_le ν f hm)

theorem of_J (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → ℝ)
    {M : ℝ} (hm : ∀ x, f x ≤ M) : ENNReal.ofReal (J ν f) = L ν f :=
  ENNReal.ofReal_toReal (L_finite ν f hm)

theorem pack (x d : ℝ) :
    ENNReal.ofReal x ≤ ENNReal.ofReal d + ENNReal.ofReal (x-d) := by
  calc
    _ = ENNReal.ofReal (d + (x-d)) := congrArg ENNReal.ofReal (by linarith)
    _ ≤ _ := ENNReal.ofReal_add_le

theorem charge (ν : Measure Y) [IsProbabilityMeasure ν] (d : ℝ) (hd : 0 ≤ d)
    {A : Set Y} (ha : MeasurableSet A) (g : Y → ℝ) {M : ℝ} (hg : ∀ x, g x ≤ M) :
    (∫⁻ y, A.indicator (fun _ => ENNReal.ofReal d) y + ENNReal.ofReal (g y) ∂ν) =
      ENNReal.ofReal (d * (ν A).toReal + J ν g) := by
  have hm : Measurable (A.indicator (fun _ => ENNReal.ofReal d)) :=
    measurable_const.indicator ha
  rw [lintegral_add_left hm, lintegral_indicator_const ha]
  change ENNReal.ofReal d * ν A + L ν g = _
  rw [ENNReal.ofReal_add (mul_nonneg hd ENNReal.toReal_nonneg) (J_nn ν g),
    ENNReal.ofReal_mul hd, ENNReal.ofReal_toReal (measure_ne_top ν A), of_J ν g hg]

theorem erase_one (ν : Measure Y) [IsProbabilityMeasure ν] (d : ℝ) (hd : 0 < d)
    (f : Y → ℝ) {M : ℝ} (hm : ∀ x, f x ≤ M) : J ν f ≤ d + J ν (D f d) := by
  have h1 : ∀ x, D f d x ≤ M := fun x => (sub_le_self _ hd.le).trans (hm x)
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hd.le (J_nn ν (D f d)))).mp
  rw [of_J ν f hm, ENNReal.ofReal_add hd.le (J_nn ν _), of_J ν _ h1]
  unfold L
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal d + ENNReal.ofReal (D f d x) ∂ν :=
      lintegral_mono fun x => pack (f x) d
    _ = _ := by
      have h : Measurable (fun _ : Y => ENNReal.ofReal d) := measurable_const
      rw [lintegral_add_left h, lintegral_const, measure_univ, mul_one]

variable [TopologicalSpace Y] [OpensMeasurableSpace Y]

theorem slices (ν : Measure Y) [IsProbabilityMeasure ν] (d : ℝ) (hd : 0 < d)
    (f : Y → ℝ) (hf : Continuous f) {M : ℝ} (hm : ∀ x, f x ≤ M) :
    J ν (D f d) ≤ d * (ν {x | d ≤ f x}).toReal + J ν (D (D f d) d) ∧
    d * (ν {x | d ≤ f x}).toReal + J ν (D f d) ≤ J ν f := by
  let A : Set Y := {x | d ≤ f x}
  have ha : MeasurableSet A :=
    (isClosed_le (continuous_const (y := d)) hf).measurableSet
  have h1 : ∀ x, D f d x ≤ M := fun x => (sub_le_self _ hd.le).trans (hm x)
  have h2 : ∀ x, D (D f d) d x ≤ M := fun x => (sub_le_self _ hd.le).trans (h1 x)
  constructor
  · have hp : 0 ≤ d * (ν A).toReal + J ν (D (D f d) d) :=
      add_nonneg (mul_nonneg hd.le ENNReal.toReal_nonneg) (J_nn ν _)
    apply (ENNReal.ofReal_le_ofReal_iff hp).mp
    rw [of_J ν _ h1, ← charge ν d hd.le ha _ h2]
    unfold L
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact pack (D f d x) d
    · have hlt : f x < d := lt_of_not_ge (show ¬ d ≤ f x from hx)
      have hz : ENNReal.ofReal (D f d x) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hlt.le)
      rw [hz]
      exact zero_le
  · apply (ENNReal.ofReal_le_ofReal_iff (J_nn ν f)).mp
    rw [← charge ν d hd.le ha _ h1, of_J ν f hm]
    unfold L
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ A
    · have hpos : 0 ≤ D f d x := sub_nonneg.mpr (show d ≤ f x from hx)
      rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_add hd.le hpos]
      exact ENNReal.ofReal_le_ofReal (by unfold D; linarith)
    · rw [Set.indicator_of_notMem hx, zero_add]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ hd.le)

variable (P : ℕ → Measure Y) (σ : Measure Y) [IsProbabilityMeasure σ]

omit [OpensMeasurableSpace Y] in
theorem upper_cell (hc : ClosedBound P σ) (F : Set Y) (hF : IsClosed F)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (P n F).toReal < (σ F).toReal + ε := by
  have h : σ F < ENNReal.ofReal ((σ F).toReal + ε) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top σ F)).mpr (lt_add_of_pos_right _ he)
  exact (eventually_lt_of_limsup_lt ((hc F hF).trans_lt h)).mono
    fun _ hn => ENNReal.toReal_lt_of_lt_ofReal hn

theorem upper_drop (hp : ∀ n, IsProbabilityMeasure (P n)) (hc : ClosedBound P σ)
    (d : ℝ) (hd : 0 < d) (k : ℕ) (f : Y → ℝ) (hf : Continuous f)
    (hb : ∀ x, f x ≤ (k : ℝ) * d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, J (P n) (D f d) ≤ J σ f + ε := by
  induction k generalizing f with
  | zero =>
    intro ε he
    have hz : ∀ x, D f d x ≤ 0 := by
      intro x
      have ht := hb x
      rw [Nat.cast_zero, zero_mul] at ht
      exact (sub_le_self _ hd.le).trans ht
    refine Eventually.of_forall fun n => ?_
    let : IsProbabilityMeasure (P n) := hp n
    have h0 : J (P n) (D f d) ≤ 0 :=
      ENNReal.toReal_le_of_le_ofReal le_rfl (L_le (P n) _ hz)
    exact h0.trans (add_nonneg (J_nn σ _) he.le)
  | succ k ih =>
    intro ε he
    have hε : 0 < ε/2 := half_pos he
    have hF : IsClosed {x | d ≤ f x} := isClosed_le continuous_const hf
    have hg : Continuous (D f d) := hf.sub continuous_const
    have hgb : ∀ x, D f d x ≤ (k : ℝ) * d := by
      intro x
      have ht := hb x
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      unfold D
      linarith only [ht]
    filter_upwards [upper_cell P σ hc _ hF _ (div_pos hε hd), ih _ hg hgb _ hε]
      with n hn hr
    let : IsProbabilityMeasure (P n) := hp n
    have ht := mul_le_mul_of_nonneg_left hn.le hd.le
    rw [mul_add, mul_div_cancel₀ _ hd.ne'] at ht
    exact (slices (P n) d hd f hf hb).1.trans
      ((add_le_add ht hr).trans (by linarith only [(slices σ d hd f hf hb).2]))

theorem upper (hp : ∀ n, IsProbabilityMeasure (P n)) (hc : ClosedBound P σ)
    (f : Y → ℝ) (hf : Continuous f) {M : ℝ} (hm : ∀ x, f x ≤ M)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, J (P n) f ≤ J σ f + ε := by
  have hd : 0 < ε/2 := half_pos he
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (ε/2))
  have hb : ∀ x, f x ≤ (k : ℝ) * (ε/2) :=
    fun x => (hm x).trans ((div_lt_iff₀ hd).mp hk).le
  filter_upwards [upper_drop P σ hp hc _ hd k f hf hb _ hd] with n hn
  let : IsProbabilityMeasure (P n) := hp n
  linarith only [hn, erase_one (P n) _ hd f hm]

theorem J_pair (ν : Measure Y) [IsProbabilityMeasure ν] (f : Y → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, 0 ≤ f x) (hm : ∀ x, f x ≤ M) :
    J ν f + J ν (fun x => M - f x) = M := by
  have hb : ∀ x, M - f x ≤ M := fun x => sub_le_self _ (h0 x)
  have hmeas : Measurable (fun x => ENNReal.ofReal (f x)) := hf.measurable.ennreal_ofReal
  have he (x : Y) : ENNReal.ofReal (f x) + ENNReal.ofReal (M - f x) =
      ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_add (h0 x) (sub_nonneg.mpr (hm x))]
    exact congrArg ENNReal.ofReal (by linarith)
  have eq : ENNReal.ofReal (J ν f + J ν (fun x => M - f x)) = ENNReal.ofReal M := by
    rw [ENNReal.ofReal_add (J_nn ν f) (J_nn ν _), of_J ν f hm,
      of_J ν (fun x => M - f x) hb]
    unfold L
    rw [← lintegral_add_left hmeas]
    simp_rw [he]
    rw [lintegral_const, measure_univ, mul_one]
  have hh := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_ofReal (add_nonneg (J_nn ν _) (J_nn ν _)),
    ENNReal.toReal_ofReal hM] at hh
  exact hh

theorem positive_test (hp : ∀ n, IsProbabilityMeasure (P n)) (hc : ClosedBound P σ)
    (f : Y → ℝ) (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x, 0 ≤ f x) (hm : ∀ x, f x ≤ M) :
    Tendsto (fun n => J (P n) f) atTop (𝓝 (J σ f)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hb : ∀ x, M - f x ≤ M := fun x => sub_le_self _ (h0 x)
    have hg : Continuous (fun x => M - f x) := continuous_const.sub hf
    filter_upwards [upper P σ hp hc _ hg hb _ (half_pos (sub_pos.mpr ha))] with n hn
    let : IsProbabilityMeasure (P n) := hp n
    linarith only [hn, ha, J_pair (P n) f hf hM h0 hm, J_pair σ f hf hM h0 hm]
  · intro b hb
    filter_upwards [upper P σ hp hc f hf hm _ (half_pos (sub_pos.mpr hb))] with n hn
    linarith only [hn, hb]

theorem integral_positive (hp : ∀ n, IsProbabilityMeasure (P n)) (hc : ClosedBound P σ)
    (f : Y → ℝ) (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x, 0 ≤ f x) (hm : ∀ x, f x ≤ M) :
    Tendsto (fun n => L (P n) f) atTop (𝓝 (L σ f)) := by
  have hfin (n : ℕ) : L (P n) f ≠ ∞ := by
    let : IsProbabilityMeasure (P n) := hp n
    exact L_finite (P n) f hm
  exact (ENNReal.tendsto_toReal_iff hfin (L_finite σ f hm)).mp
    (positive_test P σ hp hc f hf hM h0 hm)

theorem any_positive_part (hp : ∀ n, IsProbabilityMeasure (P n)) (hc : ClosedBound P σ)
    (f : Y → ℝ) (hf : Continuous f) {M : ℝ} (hm : ∀ x, f x ≤ M) :
    Tendsto (fun n => J (P n) f) atTop (𝓝 (J σ f)) := by
  have hmc : Continuous (fun x => max (f x) 0) := hf.max continuous_const
  have hb : ∀ x, max (f x) 0 ≤ max M 0 := fun x => max_le_max (hm x) le_rfl
  have h0 : ∀ x, 0 ≤ max (f x) 0 := fun x => le_max_right _ _
  have eq (ν : Measure Y) : J ν (fun x => max (f x) 0) = J ν f := by
    unfold J L
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)]
  simpa only [eq] using positive_test P σ hp hc _ hmc (le_max_right _ _) h0 hb

def WeakTests (Q : ℕ → Measure Y) (ν : Measure Y) : Prop :=
  ∀ f : Y → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    Tendsto (fun n => signed (Q n) f) atTop (𝓝 (signed ν f))

theorem tests_of_closed (hp : ∀ n, IsProbabilityMeasure (P n)) (hc : ClosedBound P σ) :
    WeakTests P σ := by
  intro f hf hb
  obtain ⟨M, hm⟩ := hb
  have hu : ∀ x, f x ≤ M := fun x => (abs_le.mp (hm x)).2
  have hl : ∀ x, - f x ≤ M := by
    intro x
    linarith only [(abs_le.mp (hm x)).1]
  exact (any_positive_part P σ hp hc f hf hu).sub
    (any_positive_part P σ hp hc _ hf.neg hl)

theorem raw_integral_counterexample (b : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hb : sourceGeneric b μ) (hp : 0 < μ (gate false)) :
    WeakTests (samples (orbit (paint b))) μ ∧
    WeakTests (samples (iteratedRaw (paint b))) (law (paint b) μ) ∧
    0 < law (paint b) μ B ∧ (∀ r : ℕ, law (paint b) μ (B ∩ C r) = 0) ∧
    ¬ progressive (law (paint b) μ) := by
  let : IsProbabilityMeasure (law (paint b) μ) := law_probability (paint b) μ
  obtain ⟨h1, h2, hw⟩ := raw_closed_counterexample b μ hb hp
  exact ⟨tests_of_closed _ _ (samples_probability _) h1,
    tests_of_closed _ _ (samples_probability _) h2, hw⟩

#print axioms KMRR41.Direct.integral_positive
#print axioms KMRR41.Direct.tests_of_closed
#print axioms KMRR41.Direct.raw_integral_counterexample

end KMRR41.Direct
