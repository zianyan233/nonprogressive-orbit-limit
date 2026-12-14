module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic.NormNum

/-!
KMRR, Inventiones §4.1, equation (4.1), k = 3.
Indices in this file are zero based: stage N has m=N+1 and H=10^(N+1).
The source point b is assumed generic for finite-window clopen tests. The
Bernoulli construction of b and the mixing proof are given in the paper.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace KMRR41

abbrev X := ℤ → Bool
abbrev Quad := X × X × X × X

def start (N : ℕ) : ℕ := 10 ^ (N + 1)
def H (N : ℕ) : ℤ := (start N : ℤ)
def m (N : ℕ) : ℤ := (N : ℤ) + 1
def phi (N : ℕ) : Finset ℕ := Finset.Ico (start N) (start N + (N+1))

theorem phi_nonempty (N : ℕ) : (phi N).Nonempty := by
  exact ⟨start N, Finset.mem_Ico.mpr (by omega)⟩

theorem phi_positive {N t : ℕ} (ht : t ∈ phi N) : 0 < t := by
  have hs : 0 < start N := by
    unfold start
    exact pow_pos (by decide : 0 < (10 : ℕ)) _
  exact lt_of_lt_of_le hs (Finset.mem_Ico.mp ht).1

theorem phi_card (N : ℕ) : (phi N).card = N+1 := by
  rw [phi, Nat.card_Ico]
  omega

theorem overlap (N : ℕ) :
    (phi N).image Nat.succ ∩ phi N =
      Finset.Ico (start N + 1) (start N + (N+1)) := by
  ext t
  simp only [phi, Finset.mem_inter, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨s, hs, hst⟩, ht⟩
    omega
  · intro ht
    exact ⟨⟨t-1, by omega, by omega⟩, by omega⟩

theorem overlap_card (N : ℕ) : ((phi N).image Nat.succ ∩ phi N).card = N := by
  rw [overlap, Nat.card_Ico]
  omega

theorem folner :
    Tendsto (fun N : ℕ => (((phi N).image Nat.succ ∩ phi N).card : ℝ) / (phi N).card)
      atTop (𝓝 1) := by
  simp only [overlap_card, phi_card, Nat.cast_add, Nat.cast_one]
  exact tendsto_natCast_div_add_atTop (1 : ℝ)

theorem m_pos (N : ℕ) : 0 < m N := by unfold m; omega
theorem m_succ (N : ℕ) : m (N+1) = m N + 1 := by unfold m; omega
theorem H_succ (N : ℕ) : H (N+1) = 10 * H N := by
  unfold H start
  rw [pow_succ (10 : ℕ) (N+1), Nat.cast_mul]
  norm_num [mul_comm]

theorem H_bound (N : ℕ) : 10 * m N ≤ H N := by
  induction N with
  | zero => norm_num [m, H, start]
  | succ N ih =>
    rw [m_succ, H_succ]
    have hp := m_pos N
    omega

theorem stage_gap {N M : ℕ} (h : N < M) :
    3 * H N + 4 * m N < H M - m M := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [H_succ, m_succ]
    have hp := m_pos M
    have hb := H_bound M
    by_cases h' : N = M
    · subst N
      omega
    · have hi := ih (by omega)
      omega

theorem internal_gaps (N : ℕ) :
    H N + 2*m N < 2*H N - m N ∧ 2*H N + 3*m N < 3*H N - m N := by
  have hp := m_pos N
  have hb := H_bound N
  omega

def inside (N : ℕ) (t : ℤ) : Prop := H N - m N ≤ t ∧ t < 3*H N + 4*m N

theorem unique_stage {N M : ℕ} {t : ℤ} (h : inside N t) (g : inside M t) : N = M := by
  unfold inside at h g
  rcases lt_trichotomy N M with hlt | heq | hgt
  · have hgap := stage_gap hlt
    omega
  · exact heq
  · have hgap := stage_gap hgt
    omega

/-- The ambient stage contains gaps, where b is unchanged. -/
def place (b : X) (N : ℕ) (t : ℤ) : Bool :=
  if H N - m N ≤ t ∧ t < H N + 2*m N then b (t - H N)
  else if 2*H N - m N ≤ t ∧ t < 2*H N + 3*m N then false
  else if 3*H N - m N ≤ t ∧ t < 3*H N + 4*m N then true
  else b t

def paint (b : X) (t : ℤ) : Bool := by
  classical
  exact if h : ∃ N, inside N t then place b h.choose t else b t

theorem paint_stage (b : X) (N : ℕ) (t : ℤ) (ht : inside N t) :
    paint b t = place b N t := by
  classical
  have h : ∃ k, inside k t := ⟨N, ht⟩
  unfold paint
  rw [dif_pos h, unique_stage h.choose_spec ht]

theorem copy_one (b : X) (N : ℕ) (t : ℤ)
    (ht : H N - m N ≤ t ∧ t < H N + 2*m N) : paint b t = b (t - H N) := by
  have hb := H_bound N
  have hp := m_pos N
  rw [paint_stage b N t (by unfold inside; omega)]
  unfold place
  rw [if_pos ht]

theorem zero_two (b : X) (N : ℕ) (t : ℤ)
    (ht : 2*H N - m N ≤ t ∧ t < 2*H N + 3*m N) : paint b t = false := by
  have hb := H_bound N
  have hp := m_pos N
  rw [paint_stage b N t (by unfold inside; omega)]
  unfold place
  rw [if_neg (by omega), if_pos ht]

theorem one_three (b : X) (N : ℕ) (t : ℤ)
    (ht : 3*H N - m N ≤ t ∧ t < 3*H N + 4*m N) : paint b t = true := by
  have hb := H_bound N
  have hp := m_pos N
  rw [paint_stage b N t (by unfold inside; omega)]
  unfold place
  rw [if_neg (by omega), if_neg (by omega), if_pos ht]

def shift (x : X) (n : ℕ) : X := fun t => x (t + (n : ℤ))
def raw (a : X) (n : ℕ) : Quad := (a, shift a n, shift a (2*n), shift a (3*n))
def model (a x : X) : Quad := (a, x, (fun _ => false), (fun _ => true))

def agreeAt (q q' : Quad) (s : ℤ) : Prop :=
  q.1 s = q'.1 s ∧ q.2.1 s = q'.2.1 s ∧
  q.2.2.1 s = q'.2.2.1 s ∧ q.2.2.2 s = q'.2.2.2 s

theorem transport (b : X) (N i : ℕ) (hi : i < N+1)
    (s : ℤ) (hl : -m N ≤ s) (hr : s ≤ m N) :
    agreeAt (raw (paint b) (start N+i)) (model (paint b) (shift b i)) s := by
  have hi' : (i : ℤ) < m N := by unfold m; omega
  have ht : ((start N + i : ℕ) : ℤ) = H N + (i : ℤ) := by
    simp only [H, Nat.cast_add]
  have h2 : ((2 * (start N + i) : ℕ) : ℤ) = 2 * (H N + (i : ℤ)) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, ht]
  have h3 : ((3 * (start N + i) : ℕ) : ℤ) = 3 * (H N + (i : ℤ)) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, ht]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change paint b (s + ((start N+i : ℕ) : ℤ)) = b (s + (i : ℤ))
    rw [ht, copy_one b N _ (by omega)]
    congr 1
    omega
  · change paint b (s + ((2*(start N+i) : ℕ) : ℤ)) = false
    rw [h2]
    exact zero_two b N _ (by omega)
  · change paint b (s + ((3*(start N+i) : ℕ) : ℤ)) = true
    rw [h3]
    exact one_three b N _ (by omega)

def readsOne (d : ℕ) (U : Set X) : Prop :=
  ∀ x y : X, (∀ s : ℤ, -(d : ℤ) ≤ s → s ≤ (d : ℤ) → x s = y s) →
    (x ∈ U ↔ y ∈ U)

def readsFour (d : ℕ) (A : Set Quad) : Prop :=
  ∀ q q' : Quad, (∀ s : ℤ, -(d : ℤ) ≤ s → s ≤ (d : ℤ) → agreeAt q q' s) →
    (q ∈ A ↔ q' ∈ A)

def hit {α : Type} (U : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ U then 1 else 0

def freq {α : Type} (F : Finset ℕ) (x : ℕ → α) (U : Set α) : ℝ :=
  (∑ n ∈ F, hit U (x n)) / (F.card : ℝ)

theorem exact_count (b : X) (N d : ℕ) (hd : d ≤ N+1) (A : Set Quad) (hA : readsFour d A) :
    (∑ n ∈ phi N, hit A (raw (paint b) n)) =
    ∑ i ∈ Finset.range (N+1), hit (model (paint b) ⁻¹' A) (shift b i) := by
  symm
  refine Finset.sum_bij (fun i _ => start N + i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_Ico.mpr (by omega)
  · intro i _ j _ h
    omega
  · intro n hn
    have hn' := Finset.mem_Ico.mp hn
    exact ⟨n-start N, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have e := hA (raw (paint b) (start N + i)) (model (paint b) (shift b i))
      (fun s h₁ h₂ => transport b N i (Finset.mem_range.mp hi) s
        (by unfold m; omega) (by unfold m; omega))
    classical
    have ep : shift b i ∈ model (paint b) ⁻¹' A ↔
        raw (paint b) (start N + i) ∈ A := e.symm
    unfold hit
    exact if_congr ep rfl rfl

theorem model_continuous (a : X) : Continuous (model a) :=
  continuous_const.prodMk (continuous_id.prodMk
    (continuous_const.prodMk continuous_const))

theorem model_reads (a : X) (d : ℕ) (A : Set Quad) (hA : readsFour d A) :
    readsOne d (model a ⁻¹' A) := by
  intro x y h
  exact hA (model a x) (model a y) (fun s hl hr => ⟨rfl, h s hl hr, rfl, rfl⟩)

def law (a : X) (μ : Measure X) : Measure Quad := μ.map (model a)

theorem law_probability (a : X) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (law a μ) := by
  unfold law
  exact Measure.isProbabilityMeasure_map (model_continuous a).measurable.aemeasurable

def sourceGeneric (b : X) (μ : Measure X) : Prop :=
  ∀ (d : ℕ) (U : Set X), IsClopen U → readsOne d U →
    Tendsto (fun N : ℕ => freq (Finset.range (N+1)) (shift b) U)
      atTop (𝓝 (μ U).toReal)

def phiGeneric (a : X) (μ : Measure X) : Prop :=
  ∀ (d : ℕ) (U : Set X), IsClopen U → readsOne d U →
    Tendsto (fun N : ℕ => freq (phi N) (shift a) U) atTop (𝓝 (μ U).toReal)

def jointLimit (a : X) (σ : Measure Quad) : Prop :=
  ∀ (d : ℕ) (A : Set Quad), IsClopen A → readsFour d A →
    Tendsto (fun N : ℕ => freq (phi N) (raw a) A) atTop (𝓝 (σ A).toReal)

theorem joint_limit (b : X) (μ : Measure X) (hb : sourceGeneric b μ) :
    jointLimit (paint b) (law (paint b) μ) := by
  intro d A hc hA
  have hm := model_continuous (paint b)
  have h := hb d (model (paint b) ⁻¹' A) (hc.preimage hm) (model_reads (paint b) d A hA)
  unfold law
  rw [Measure.map_apply hm.measurable hc.isOpen.measurableSet]
  apply h.congr'
  filter_upwards [eventually_ge_atTop d] with N hN
  unfold freq
  rw [exact_count b N d (by omega) A hA, phi_card, Finset.card_range]

theorem phi_generic (b : X) (μ : Measure X) (hb : sourceGeneric b μ) :
    phiGeneric (paint b) μ := by
  intro d U hc hU
  let proj : Quad → X := fun q => q.2.1
  have hp : Continuous proj := continuous_fst.comp continuous_snd
  have ha : readsFour d (proj ⁻¹' U) := by
    intro q q' he
    exact hU (proj q) (proj q') (fun s hl hr => (he s hl hr).2.1)
  have hj := joint_limit b μ hb d (proj ⁻¹' U) (hc.preimage hp) ha
  unfold law at hj
  rw [Measure.map_apply (model_continuous (paint b)).measurable
    (hc.preimage hp).isOpen.measurableSet] at hj
  have he : model (paint b) ⁻¹' (proj ⁻¹' U) = U := by
    ext x
    rfl
  rw [he] at hj
  apply hj.congr'
  exact Eventually.of_forall fun N => by
    classical
    unfold freq
    refine congrArg (fun v : ℝ => v / ((phi N).card : ℝ)) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have ep : raw (paint b) i ∈ proj ⁻¹' U ↔ shift (paint b) i ∈ U := Iff.rfl
    unfold hit
    exact if_congr ep rfl rfl

def gate (v : Bool) : Set X := {x | x 0 = v}

def box (U V W : Set X) : Set Quad := {q | q.2.1 ∈ U ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ W}
def back (U V W : Set X) (r : ℕ) : Set Quad :=
  {q | shift q.1 r ∈ U ∧ shift q.2.1 r ∈ V ∧ shift q.2.2.1 r ∈ W}

/-- Definition 3.1 for k=3; box ∩ back is exactly the diagonal-shift test. -/
def progressive (σ : Measure Quad) : Prop :=
  ∀ U V W : Set X, IsOpen U → IsOpen V → IsOpen W → 0 < σ (box U V W) →
    Set.Infinite {r : ℕ | 0 < r ∧ 0 < σ (box U V W ∩ back U V W r)}

theorem gate_clopen (v : Bool) : IsClopen (gate v) :=
  (isClopen_discrete ({v} : Set Bool)).preimage (continuous_apply (0 : ℤ))

theorem shift_continuous (r : ℕ) : Continuous (fun x : X => shift x r) :=
  continuous_pi fun t => continuous_apply (t + (r : ℤ))

theorem box_clopen (u v w : Bool) : IsClopen (box (gate u) (gate v) (gate w)) := by
  have h₁ : Continuous (fun q : Quad => q.2.1) := continuous_fst.comp continuous_snd
  have h₂ : Continuous (fun q : Quad => q.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h₃ : Continuous (fun q : Quad => q.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact ((gate_clopen u).preimage h₁).inter
    (((gate_clopen v).preimage h₂).inter ((gate_clopen w).preimage h₃))

theorem back_clopen (u v w : Bool) (r : ℕ) :
    IsClopen (back (gate u) (gate v) (gate w) r) := by
  have h₀ : Continuous (fun q : Quad => shift q.1 r) :=
    (shift_continuous r).comp continuous_fst
  have h₁ : Continuous (fun q : Quad => shift q.2.1 r) :=
    (shift_continuous r).comp (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun q : Quad => shift q.2.2.1 r) :=
    (shift_continuous r).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact ((gate_clopen u).preimage h₀).inter
    (((gate_clopen v).preimage h₁).inter ((gate_clopen w).preimage h₂))

def B : Set Quad := box (gate false) (gate false) (gate true)
def C (r : ℕ) : Set Quad := back (gate false) (gate false) (gate true) r

theorem positive_box_identity (a : X) (μ : Measure X) :
    law a μ B = μ (gate false) := by
  have h : model a ⁻¹' B = gate false := by
    ext x
    simp [B, box, gate, model]
  have hc : IsClopen B := box_clopen false false true
  unfold law
  rw [Measure.map_apply (model_continuous a).measurable hc.isOpen.measurableSet, h]

theorem no_return (a : X) (μ : Measure X) (r : ℕ) :
    law a μ (B ∩ C r) = 0 := by
  have h : model a ⁻¹' (B ∩ C r) = ∅ := by
    ext x
    simp [B, C, box, back, gate, model, shift]
  have hc : IsClopen (B ∩ C r) :=
    (box_clopen false false true).inter (back_clopen false false true r)
  unfold law
  rw [Measure.map_apply (model_continuous a).measurable hc.isOpen.measurableSet,
    h, measure_empty]

theorem not_progressive (a : X) (μ : Measure X) (hp : 0 < μ (gate false)) :
    ¬ progressive (law a μ) := by
  intro h
  have hB : 0 < law a μ B := by rw [positive_box_identity]; exact hp
  have hinf := h (gate false) (gate false) (gate true)
    (gate_clopen false).isOpen (gate_clopen false).isOpen (gate_clopen true).isOpen hB
  obtain ⟨r, _, hr⟩ := hinf.nonempty
  change 0 < law a μ (B ∩ C r) at hr
  rw [no_return] at hr
  exact (lt_irrefl _) hr

theorem raw_counterexample_core (b : X) (μ : Measure X)
    (hb : sourceGeneric b μ) (hp : 0 < μ (gate false)) :
    phiGeneric (paint b) μ ∧ jointLimit (paint b) (law (paint b) μ) ∧
    0 < law (paint b) μ B ∧ (∀ r : ℕ, law (paint b) μ (B ∩ C r) = 0) ∧
    ¬ progressive (law (paint b) μ) := by
  exact ⟨phi_generic b μ hb, joint_limit b μ hb, by rw [positive_box_identity]; exact hp,
    no_return (paint b) μ, not_progressive (paint b) μ hp⟩

#print axioms KMRR41.folner
#print axioms KMRR41.transport
#print axioms KMRR41.exact_count
#print axioms KMRR41.raw_counterexample_core

end KMRR41
