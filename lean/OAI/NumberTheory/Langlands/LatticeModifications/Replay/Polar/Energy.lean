module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Slices
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Energy increment on refining by signs

Use an affine minorant (slope `2t`) of normalized squared density.
Refine buckets by a sign and adjust slope slightly to reward the child put
last. On swapping the refinement order the first-order capacity effects
cancel (modularity); the total first-order gain measures polarization gap.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

variable {J B : Type} [LinearOrder B]

/-- Capacity `x` is modular, dominates increments of mass `y`. -/
structure Budget (x y : Set J → ℝ) : Prop where
  mod (s t) : x (s ∪ t) + x (s ∩ t) = x s + x t
  mono : Monotone y
  diff {s t : Set J} : s ⊆ t → y t - y s ≤ x t - x s

variable (p : J → B) (x y : Set J → ℝ) (t : B → ℝ)

def cell (b : B) : ℝ :=
  2 * t b * (y (upto p b) - y (pre p b)) -
    t b ^ 2 * (x (upto p b) - x (pre p b))

def energy [Fintype B] : ℝ := ∑ b, cell p x y t b

private lemma tangent {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (t : ℝ) :
    2*t*y - t^2*x ≤ x := by
  nlinarith [mul_nonneg (sq_nonneg (t-1)) hy, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]

lemma energy_le [Fintype B] (h : Budget x y) : energy p x y t ≤ x Set.univ - x ∅ := by
  rw [← telescopes p]
  exact Finset.sum_le_sum fun b _ =>
    tangent (sub_nonneg.mpr (h.mono (pre_sub ..))) (h.diff (pre_sub ..)) _

def bend (t : B → ℝ) (σ : ℝ) (b : B ×ₗ Bool) : ℝ :=
  if (ofLex b).2 then t (ofLex b).1 + σ else t (ofLex b).1 - σ

variable (σ : ℝ) (d : J → Bool)

private lemma splits (b : B) (c : Bool) :
    pre (refineBy p d c) (toLex (b,false)) = pre p b ∧
    upto (refineBy p d c) (toLex (b,false)) = slice p b d c ∧
    pre (refineBy p d c) (toLex (b,true)) = slice p b d c ∧
    upto (refineBy p d c) (toLex (b,true)) = upto p b := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals ext; simp [pre, upto, slice, refineBy, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_le_toLex]
  · rw [show ∀ a b : Bool, (a ^^ b) ≤ false ↔ a = b by decide]
  · rw [show ∀ a b : Bool, (a ^^ b) < true ↔ a = b by decide]
  · exact le_iff_lt_or_eq.symm

private lemma local_gain (h : Budget x y) (b : B) :
    (∑ a, cell (refineBy p d false) x y (bend t σ) (toLex (b,a))) +
    (∑ a, cell (refineBy p d true) x y (bend t σ) (toLex (b,a))) =
    2 * cell p x y t b + 4 * σ * gap p y d b -
      2 * σ^2 * (x (upto p b) - x (pre p b)) := by
  have he := h.mod (slice p b d false) (slice p b d true)
  rw [slice_union, slice_inter] at he
  have he' : x (slice p b d true) = _ := (eq_sub_of_add_eq' he.symm)
  simp [cell, splits, bend, he', gap]
  ring

lemma energy_gain [Fintype B] (h : Budget x y) :
    ∃ c, energy p x y t + 2 * σ * (∑ b, gap p y d b) - σ^2 * (x Set.univ - x ∅) ≤
      energy (refineBy p d c) x y (bend t σ) := by
  have he :
      energy (refineBy p d false) x y (bend t σ) + energy (refineBy p d true) x y (bend t σ) =
      2 * energy p x y t + 4 * σ * (∑ b, gap p y d b) - 2 * σ^2 * (x Set.univ - x ∅) := by
    have split (f : B ×ₗ Bool → ℝ) : ∑ a, f a = ∑ b, ∑ c, f (toLex (b,c)) :=
      (Equiv.sum_comp toLex f).symm.trans (Fintype.sum_prod_type _)
    unfold energy
    rw [split, split, ← Finset.sum_add_distrib, ← telescopes p,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => local_gain p x y t σ d h b
  by_contra! hn
  linarith [hn false, hn true]

open Recording

private lemma gain_bound {σ C M R ρ g : ℝ} (hs : 0 < σ) (hm : σ * M ≤ ρ)
    (hr : 0 < R) (hc : C ≤ M * R) (hg : ρ * R ≤ g) :
    σ * ρ * R ≤ 2 * σ * g - σ^2 * C := by
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg σ),
    mul_le_mul_of_nonneg_left hm (mul_pos hs hr).le, mul_le_mul_of_nonneg_left hg hs.le]

theorem polarize (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    ∃ n : ℕ, ∀ {J : Type} {H : Set (J → Bool)} {x y : Set J → ℝ} {R : ℝ},
      IsCode H → (fun _ => true) ∈ H → Budget x y → 0 < R → x Set.univ - x ∅ ≤ M * R →
      ∃ (B : Type) (_ : Fintype B) (_ : LinearOrder B) (p : J → B),
        Fintype.card B ≤ n ∧ Masks p H n ∧ ∀ d ∈ H, ∑ b, gap p y d b ≤ ρ * R := by
  let σ := ρ / (M + 1)
  have hs : 0 < σ := div_pos hρ (by linarith)
  have ht : σ * M ≤ ρ := by
    have : σ * (M + 1) = ρ := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (M / (σ * ρ))
  refine ⟨4 ^ k, ?_⟩
  intro J H x y R hc hH h hR hx
  by_contra! hn
  have iter (i : ℕ) (hi : i ≤ k) :
      ∃ (B : Type) (_ : Fintype B) (_ : LinearOrder B) (p : J → B) (t : B → ℝ),
        Fintype.card B ≤ 4 ^ i ∧ Masks p H (4 ^ i) ∧ (i:ℝ) * (σ * ρ) * R ≤ energy p x y t := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact ⟨Unit, inferInstance, inferInstance, fun _ => (), fun _ => 0, by simp, masks_unit hc,
        by simp [energy, cell]⟩
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      obtain ⟨B,ff,o,p,t,hB,hp,he⟩ := ih hi'
      have hi4 : 4 ^ i ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hi'
      obtain ⟨d,hd,hg⟩ := hn B ff o p (hB.trans hi4) (hp.mono hi4)
      obtain ⟨c,hc'⟩ := energy_gain p x y t σ d h
      rw [pow_succ]
      refine ⟨_,inferInstance,inferInstance,refineBy p d c,bend t σ,?_, hp.step hc hH hd c, ?_⟩
      · rw [← Fintype.card_congr toLex, Fintype.card_prod, Fintype.card_bool]
        omega
      · refine le_trans ?_ hc'
        rw [Nat.cast_succ]
        linarith only [he, gain_bound hs ht hR hx hg.le]
  obtain ⟨_,_,_,p,t,-,-,he⟩ := iter k le_rfl
  have he' := he.trans ((energy_le p x y t h).trans hx)
  exact ((div_lt_iff₀ (mul_pos hs hρ)).mp hk).not_ge ((mul_le_mul_iff_left₀ hR).mp he')

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
