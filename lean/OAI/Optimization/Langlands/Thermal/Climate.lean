module

public import OAI.Optimization.Langlands.Thermal.Packing
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

structure Climate where
  P : ℕ
  N : ℕ
  hP : 10 ≤ P
  hN : N = 2 ^ (P ^ 40)

namespace Climate

variable (C : Climate)

instance : NeZero C.N := ⟨by rw [C.hN]; positivity⟩

def p : ℝ := C.P

def θ : ℝ := 1 / C.p ^ 34

def r : ℝ := 1 - C.θ

def ε : ℝ := tol C.P

abbrev Index := Fin C.N

abbrev Leg := Option C.Index

/-- Signed leg coefficient. -/
def a : C.Leg → ℝ
  | none => -C.r⁻¹
  | some _ => C.θ⁻¹

@[simp] theorem a_none : C.a none = -C.r⁻¹ := rfl

@[simp] theorem a_some (i) : C.a (some i) = C.θ⁻¹ := rfl

theorem ε_eq : C.ε = 1 / C.p ^ 1000 := rfl

theorem ten : 10 ≤ C.p := by unfold p; exact_mod_cast C.hP

theorem one : 1 ≤ C.p := by linarith [C.ten]

theorem ppos : 0 < C.p := by linarith [C.one]

theorem Npos : 0 < (C.N : ℝ) := by rw [C.hN]; positivity

theorem high {i j : ℕ} (h : i < j) : 10 * C.p ^ i ≤ C.p ^ j := calc
  _ ≤ C.p * C.p ^ i := by have := C.ppos; gcongr; exact C.ten
  _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ C.one h

theorem ten_pow {i : ℕ} (hi : 0 < i) : 10 ≤ C.p ^ i := by simpa using C.high hi

theorem θr : C.θ + C.r = 1 := by unfold r; ring

theorem θpos : 0 < C.θ := by have := C.ppos; unfold θ; positivity

theorem θsmall : C.θ ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (C.ten_pow (by decide))

theorem θone : C.θ < 1 := by linarith [C.θsmall]

theorem rhalf : 1 / 2 ≤ C.r := by linarith [C.θr, C.θsmall]

theorem rpos : 0 < C.r := by linarith [C.rhalf]

theorem rone : C.r < 1 := by linarith [C.θr, C.θpos]

theorem εpos : 0 < C.ε := by rw [C.ε_eq]; exact one_div_pos.mpr (pow_pos C.ppos _)

theorem a_ne (l : C.Leg) : C.a l ≠ 0 := by
  cases l <;> simp [C.rpos.ne', C.θpos.ne']

theorem ε_horizon : C.ε * horizon C.P = C.p ^ 10 := by
  rw [C.ε_eq, show horizon C.P = C.p ^ (1000+10) from rfl, pow_add,
    ← mul_assoc, one_div, inv_mul_cancel₀ (pow_pos C.ppos _).ne', one_mul]

end Climate

section Average

variable {ι : Type*} [Fintype ι] {f g : ι → ℝ}

theorem av_mono (h : ∀ i, f i ≤ g i) : 𝔼 i, f i ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i

theorem av_congr (h : ∀ i, f i = g i) : 𝔼 i, f i = 𝔼 i, g i :=
  Finset.expect_congr rfl fun i _ => h i

theorem av_nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i

theorem av_le [Nonempty ι] {a : ℝ} (h : ∀ i, f i ≤ a) : 𝔼 i, f i ≤ a :=
  (av_mono h).trans_eq (Fintype.expect_const a)

theorem le_av [Nonempty ι] {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  (Fintype.expect_const a).symm.trans_le (av_mono h)

theorem av_one {C : Climate} {f : C.Index → ℝ} (h : ∀ i, 0 ≤ f i) (i : C.Index) :
    f i ≤ C.N * 𝔼 j, f j := by
  rw [show (C.N : ℝ) = Fintype.card C.Index by simp [Climate.Index],
    Fintype.card_mul_expect]
  exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

variable {α : Type*}

theorem tendsto_av {u : Filter α} {G : α → ι → ℝ}
    (h : ∀ i, Tendsto (G · i) u (𝓝 (g i))) :
    Tendsto (fun x => 𝔼 i, G x i) u (𝓝 (𝔼 i, g i)) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun i _ => h i).div_const _

variable [MeasurableSpace α] {μ : Measure α} {G : α → ι → ℝ}

theorem integrable_av (h : ∀ i, Integrable (G · i) μ) :
    Integrable (fun x => 𝔼 i, G x i) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun i _ => h i).div_const _

theorem integral_av (h : ∀ i, Integrable (G · i) μ) :
    (∫ x, 𝔼 i, G x i ∂μ) = 𝔼 i, ∫ x, G x i ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum _ (fun i _ => h i)]

end Average

universe u

/-- Common bound, chosen after probe. -/
theorem range_all {L : Type*} [CompleteLattice L] {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Score L} (h : ∀ i, (F i).Bounded) :
    ∃ b > 0, ∀ i, (F i).InRange (-b) b := by
  choose d _ hd using fun i => (h i).exists_inRange
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  refine ⟨max 1 (d i), by positivity, fun j => ?_⟩
  have e := (hi j (Finset.mem_univ _)).trans (le_max_right 1 _)
  exact (hd j).mono (neg_le_neg e) e

/-- Bundle input to packing. -/
structure Probe (C : Climate) where
  L : Type u
  [lat : CompleteLattice L]
  [ranked : Ranked L]
  [ok : CutOK L]
  norm : rk (⊤ : L) = 1
  G : C.Leg → Score L
  b : ℝ
  bpos : 0 < b
  range (l) : (G l).InRange (-b) b
  centered (l) : (G l).mean = 0
  small (l) : (G l).d2 0 ≤ C.p
  lower (i) : 1 - C.ε ≤ (G none).d2 (G (some i)) ^ 2

attribute [instance] Probe.lat Probe.ranked Probe.ok

variable {C : Climate}

theorem Probe.bounded (P : Probe C) (l) : (P.G l).Bounded := (P.range l).bounded

def Probe.Collision (P : Probe C) : Prop :=
  ∃ i j, i ≠ j ∧ (P.G (some i)).d2 (P.G (some j)) ^ 2 ≤ 1 / C.p ^ 8

def Probe.Tested (P : Probe.{u} C) : Prop :=
  ∃ M : ℕ → Type u, ∃ _ : ∀ n, CompleteLattice (M n),
    ∃ _ : ∀ n, Ranked (M n), ∃ _ : ∀ n, CutOK (M n),
    ∃ s : ∀ n, IndepPair (M n) P.L (M (n+1)), Test C.P P.G s

theorem packing_of_probe
    (h : ∀ (C : Climate) (P : Probe.{u} C), P.Tested → P.Collision) : Packing.{u} := by
  intro p N _ hp hN L _ _ _ G M _ _ _ s t
  let C : Climate := ⟨p, N, hp, hN⟩
  obtain ⟨b, bp, hb⟩ := range_all t.bounded
  let P : Probe C := {
    L := L
    norm := t.norm
    G := G
    b := b
    bpos := bp
    range := hb
    centered := t.centered
    small := t.small
    lower := t.lower
  }
  exact h C P ⟨M, inferInstance, inferInstance, inferInstance, s, t⟩

end OAI.Optimization.Langlands.Thermal
