module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Vertex pricing

The vertex path with given increments, going from `p y` to `y`.
Strict negative combinations of increments (with lengths increasing in
a period) are strictly positive combinations of **all** vertex prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {n : ℕ} {A : Type*} [AddCommGroup A]

lemma sum_increments (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  calc
    _ = ((∑ i, f i) - f 0) - ((∑ i, f i) - f (Fin.last n)) := by
      congr 1
      · rw [Fin.sum_univ_succ f, add_sub_cancel_left]
      · rw [Fin.sum_univ_castSucc f, add_sub_cancel_right]
    _ = _ := by abel

section
variable [Module ℚ A] (p : ℕ) (x : Fin n → A)

def pricePath (v : Fin (n+1)) : A :=
  Fin.induction ((-(p:ℚ)/(p-1)) • (∑ i, x i)) (fun i y => y + x i) v

lemma pricePath_zero : pricePath p x 0 = (-(p:ℚ)/(p-1)) • (∑ i, x i) := rfl

lemma pricePath_succ (i : Fin n) :
    pricePath p x i.succ = pricePath p x i.castSucc + x i := by
  simp [pricePath]

lemma pricePath_cycle (hp : 1 < p) :
    pricePath p x 0 = p • pricePath p x (Fin.last n) := by
  have hs := sum_increments (pricePath p x)
  simp_rw [pricePath_succ, add_sub_cancel_left] at hs
  rw [eq_sub_iff_add_eq] at hs
  rw [← hs, pricePath_zero, ← Nat.cast_smul_eq_nsmul ℚ,
      show (∑ i, x i) + _ = (1 + -(p:ℚ)/(p-1)) • (∑ i, x i) by
        rw [add_smul,one_smul],
      ← mul_smul]
  congr 1
  have : 0 < (p:ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
  field_simp
  ring

lemma map_pricePath {B : Type*} [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B)
    (v) : f (pricePath p x v) = pricePath p (fun i => f (x i)) v := by
  induction v using Fin.induction with
  | zero => rw [pricePath_zero, pricePath_zero, map_smul, map_sum]
  | succ i ih => rw [pricePath_succ, pricePath_succ, map_add, ih]

end

lemma insert_spread (p : ℝ) (hp : 1 < p) (w : Fin n → ℝ)
    (h : StrictMono w) (hq : ∀ i j, w i < p * w j) :
    ∃ t : ℝ, t < p*t ∧ ∀ i, t < w i ∧ w i < p*t := by
  cases n with
  | zero => exact ⟨1,by simpa, fun i => Fin.elim0 i⟩
  | succ n =>
    have p0 := zero_lt_one.trans hp
    obtain ⟨t,ht,ht'⟩ := exists_between
      ((div_lt_iff₀' p0).mpr (hq (Fin.last n) 0))
    rw [div_lt_iff₀' p0] at ht
    have e (i) : t < w i ∧ w i < p*t :=
      ⟨ht'.trans_le (h.monotone (Fin.zero_le _)),
       (h.monotone (Fin.le_last _)).trans_lt ht⟩
    exact ⟨t,(e 0).1.trans (e 0).2,e⟩

lemma vertex_weights (p : ℝ) (hp : 1 < p) (w : Fin n → ℝ)
    (h : StrictMono w) (hq : ∀ i j, w i < p * w j)
    [Module ℝ A] (y : Fin (n+1) → A) (hy : y 0 = p • y (Fin.last n)) :
    ∃ c : Fin (n+1) → ℝ, (∀ v, 0 < c v) ∧
      ∑ v, c v • y v = ∑ i, (-w i) • (y i.succ - y i.castSucc) := by
  obtain ⟨t,hlt,ht⟩ := insert_spread p hp w h hq
  let l : Fin (n+1) → ℝ := Fin.cons t w
  let r : Fin (n+1) → ℝ := Fin.snoc w (p*t)
  suffices hl : ∀ v, l v < r v by
    refine ⟨fun v => r v - l v, fun v => sub_pos.mpr (hl v), ?_⟩
    simp only [sub_smul, neg_smul, smul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun v => l v • y v)]
    simp only [r,l, Fin.cons_zero, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]
    rw [hy, ← mul_smul, mul_comm t]
    abel
  have hi (i : Fin n) : w i < r i.succ := by
    generalize e : i.succ = v
    cases v using Fin.lastCases with
    | last => simpa [r] using (ht i).2
    | cast j =>
      have hj : i < j := show i.castSucc < j.castSucc by rw [← e]; exact Fin.castSucc_lt_succ
      simpa [r] using h hj
  have h0 (v) : t < r v := by
    cases v using Fin.lastCases with
    | last => simpa [r]
    | cast i => simpa [r] using (ht i).1
  intro v
  cases v using Fin.cases with
  | zero => simpa [l] using h0 0
  | succ i => simpa [l] using hi i

lemma pricePath_weights (p : ℕ) (hp : 1 < p) (w : Fin n → ℝ)
    (h : StrictMono w) (hq : ∀ i j, w i < p * w j)
    [Module ℝ A] [Module ℚ A] (x : Fin n → A) :
    ∃ c : Fin (n+1) → ℝ, (∀ v, 0 < c v) ∧
      ∑ v, c v • pricePath p x v = ∑ i, (-w i) • x i := by
  obtain ⟨c,hc,e⟩ := vertex_weights (p:ℝ) (by exact_mod_cast hp) w h hq
    (pricePath p x) (by rw [pricePath_cycle _ _ hp, Nat.cast_smul_eq_nsmul])
  simp_rw [pricePath_succ, add_sub_cancel_left] at e
  exact ⟨c,hc,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
