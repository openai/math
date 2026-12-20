module

public import OAI.NumberTheory.ShaFiniteness.Base
public import Mathlib.Order.Interval.Basic
public import Mathlib.Tactic.LinearCombination

/-!
## Lattice and parameter notation for thermal packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal


section Lattice

/-- Submodularity for real functions. -/
def Submod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

/-- Dual to `Submod`. -/
def Supermod {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)

/-- A nonempty closed interval. We use these for binning by the optimum test. -/
abbrev Seg (L : Type*) [LE L] := NonemptyInterval L

namespace Seg

variable {L : Type*} [Lattice L] (I : Seg L) {x y : L}

/-- Interval with given endpoint inequality. -/
@[simps!] def mk (h : x ≤ y) : Seg L := ⟨(x, y), h⟩

lemma fst_mem : I.fst ∈ I := ⟨le_rfl, I.fst_le_snd⟩
lemma snd_mem : I.snd ∈ I := ⟨I.fst_le_snd, le_rfl⟩
lemma mem_mono {J : Seg L} (h : J ≤ I) (hx : x ∈ J) : x ∈ I :=
  ⟨h.1.trans hx.1, hx.2.trans h.2⟩

lemma inf_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I :=
  ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
lemma sup_mem (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩

/-- Left subinterval ending at x. -/
@[simps!] def left (h : x ∈ I) : Seg L := mk h.1

/-- Right subinterval starting at x. -/
@[simps!] def right (h : x ∈ I) : Seg L := mk h.2

lemma left_le (h : x ∈ I) : I.left h ≤ I := ⟨le_rfl, h.2⟩
lemma right_le (h : x ∈ I) : I.right h ≤ I := ⟨h.1, le_rfl⟩

/-- Restriction of a cut to a segment. -/
def res (x : L) : L := I.fst ⊔ (x ⊓ I.snd)

lemma res_mem (x : L) : I.res x ∈ I := ⟨le_sup_left, sup_le I.fst_le_snd inf_le_right⟩

lemma res_eq (h : x ∈ I) : I.res x = x := by simp [res, h.1, h.2]

lemma res_mono : Monotone I.res := fun _ _ h => sup_le_sup_left (inf_le_inf_right _ h) _

section
variable [BoundedOrder L]

lemma top_fst : (⊤ : Seg L).fst = ⊥ := rfl
lemma top_snd : (⊤ : Seg L).snd = ⊤ := rfl
lemma mem_top (x : L) : x ∈ (⊤ : Seg L) := ⟨bot_le, le_top⟩

@[simp] lemma res_bot : I.res ⊥ = I.fst := by simp [res]
@[simp] lemma res_top : I.res ⊤ = I.snd := by simp [res, I.fst_le_snd]

end

/-- Increment across a segment. -/
def d (f : L → ℝ) : ℝ := f I.snd - f I.fst

lemma d_nonneg {f : L → ℝ} (h : Monotone f) : 0 ≤ I.d f :=
  sub_nonneg.mpr (h I.fst_le_snd)

lemma d_split (h : x ∈ I) (f : L → ℝ) :
    (I.left h).d f + (I.right h).d f = I.d f := by simp [d]

end Seg

/-- Superadditive quantity on intervals. -/
structure Budget {L : Type*} [Lattice L] (cost : Seg L → ℝ) : Prop where
  nn (I) : 0 ≤ cost I
  split (I : Seg L) {x : L} (h : x ∈ I) : cost (I.left h) + cost (I.right h) ≤ cost I

lemma Budget.mono {L : Type*} [Lattice L] {cost : Seg L → ℝ}
    (b : Budget cost) : Monotone cost := by
  intro I J h
  have h₁ := J.mem_mono h I.snd_mem
  have h₂ : I.fst ∈ J.left h₁ := ⟨h.1, I.fst_le_snd⟩
  have left := le_of_add_le_of_nonneg_left (b.split J h₁) (b.nn _)
  exact (le_of_add_le_of_nonneg_right (b.split _ h₂) (b.nn _)).trans left

end Lattice

open scoped BigOperators

/-- Alphabet size. -/
def N (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

theorem N_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < N ι := by
  exact Nat.cast_pos.mpr Fintype.card_pos

section
variable {ι : Type*} [Fintype ι] {f g : ι → ℝ} {a : ℝ}

lemma avg_le (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i
lemma avg_nn (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i
lemma avg_congr (h : ∀ i, f i = g i) : (𝔼 i, f i) = 𝔼 i, g i := by rw [funext h]
lemma N_mul_avg (f : ι → ℝ) : N ι * (𝔼 i, f i) = ∑ i, f i := by
  simp [N]
lemma single_le_avg (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ N ι * (𝔼 i, f i) := by
  rw [N_mul_avg]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)

variable [Nonempty ι]

lemma avg_le_const (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  Finset.expect_le Finset.univ_nonempty (fun i _ => h i)
lemma le_avg (h : ∀ i, a ≤ f i) : a ≤ 𝔼 i, f i :=
  Finset.le_expect Finset.univ_nonempty (fun i _ => h i)
end

section

variable (p : Param)

/-- Thermal exponents `ρ`, `θ` sum to one. -/
@[money_unfold] def θ : ℝ := 1 / p.P^80

def ρ : ℝ := 1 - θ p

/-- Scale relating margin and slope. -/
def K : ℝ := 1 / ρ p + 1 / θ p

/-- Probe cap. -/
@[money_unfold] def M : ℝ := p.P^2

/-- Slack parameter for near-extremality. -/
@[money_unfold] def δ : ℝ := 1 / p.P^1000

lemma ρ_add_θ : ρ p + θ p = 1 := sub_add_cancel _ _
lemma θ_pos : 0 < θ p := one_div_pos.mpr (pow_pos p.P_pos _)

@[money_add ρ] lemma ρ_half : 1/2 < ρ p := by
  unfold ρ; rw [lt_sub_comm]; money

@[money_add ρ] lemma ρ_lt_one : ρ p < 1 := sub_lt_self _ (θ_pos p)

lemma ρ_pos : 0 < ρ p := lt_trans (by norm_num) (ρ_half p)

@[money_add K] lemma K_eq : K p = 1 / (ρ p * θ p) := by
  unfold K
  have := θ_pos p
  have := ρ_pos p
  field_simp
  linear_combination ρ_add_θ p

lemma K_pos : 0 < K p := K_eq p ▸ one_div_pos.mpr (mul_pos (ρ_pos p) (θ_pos p))

lemma K_ρ : K p * ρ p = 1 / θ p := by
  rw [K_eq]
  field_simp [(ρ_pos p).ne']
lemma K_θ : K p * θ p = 1 / ρ p := by
  rw [K_eq]
  field_simp [(θ_pos p).ne']

lemma M_pos : 0 < M p := pow_pos p.P_pos _
lemma δ_pos : 0 < δ p := one_div_pos.mpr (pow_pos p.P_pos _)

end

end OAI.NumberTheory.ShaFiniteness.Thermal
