module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Depth
import Mathlib.Tactic.Linarith

/-!
# Subdivision and rate comparison
-/
@[expose] public section

noncomputable section

open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

variable {A : Amp} {I T : Type}
variable [Fintype I] [Fintype T] {r : Rig A I T} {P : Projection A I T}


private lemma dyadic {a b : ℝ} (M : ℝ) (h : ∀ n : ℕ, a ≤ b + (1/2)^n*M) : a ≤ b := by
  rcases le_or_gt M 0 with hm | hm
  · linarith [h 0]
  by_contra! hba
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hba) hm)
    (show (1:ℝ)/2 < 1 by norm_num)
  linarith [(lt_div_iff₀ hm).mp hn, h n]

private lemma bisect (a b : Level A) :
    ∃ c, a ⊓ b ≤ c ∧ c ≤ a ∧ dif c b = dif a b / 2 ∧ dif a (c ⊔ b) = dif a b / 2 := by
  rcases le_total a b with l|l
  · refine ⟨a, inf_le_left, le_rfl, ?_⟩
    simp [sup_eq_right.mpr l, dif_zero _ _ l]
  let c : Level A := ⟨(a.1+b.1)/2, by constructor <;> linarith [a.2.1,a.2.2,b.2.1,b.2.2]⟩
  have lo : b ≤ c := by change b.1 ≤ _/2; linarith [show b.1 ≤ a.1 from l]
  have hi : c ≤ a := by change _/2 ≤ a.1; linarith [show b.1 ≤ a.1 from l]
  refine ⟨c, inf_le_right.trans lo, hi, ?_⟩
  simp only [sup_eq_left.mpr lo, dif_min, inf_eq_right.mpr l, inf_eq_right.mpr lo,
    inf_eq_right.mpr hi]
  unfold c
  constructor <;> ring

namespace ReadsArc

variable (h : ReadsArc r P)
include h

lemma sharp {H} (hH : r.long ≤ H) (o) {i j : I} (hij : i ≠ j)
    {x y} (hx : Spots i x y) (hy : Spots j y x) :
    dif (y j) (x j) * r.α i j * P.jump o i (x i) (y i) ≤ P.cost H o x y ∧
    P.cost H o x y ≤ dif (y j) (x j) * (r.R*r.α i j) * P.jump o i (x i) (y i) := by
  rw [← h.pace_diff hx]
  let c := r.R*r.α i j
  have sharp (n : ℕ) :
      (dif (y j) (x j) * r.α i j - ((1/2)^n * dif (x i) (y i)) * c) *
        (P.pace o x - P.pace o (x ⊓ y)) ≤ P.cost H o x y ∧
      P.cost H o x y ≤
        (((1/2)^n * dif (x i) (y i) + dif (y j) (x j)) * c) *
         (P.pace o x - P.pace o (x ⊓ y)) := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero, one_mul, h.pace_diff hx]
      exact h.cost_pair hH o hij hx hy
    | succ n ih =>
      choose z lo hi e f using fun k => bisect (x k) (y k)
      have l : x ⊓ y ≤ z := lo
      have u : z ≤ x := hi
      obtain ⟨a,b⟩ := ih (x := z) (y := y) (fun k h => (hi k).trans (hx k h))
        (fun k h => (le_inf (hy k h) le_rfl).trans (lo k))
      obtain ⟨a',b'⟩ := ih (x := x) (y := z ⊔ y) (fun k h => (hx k h).trans le_sup_right)
        (fun k h => sup_le (hi k) (hy k h))
      have zmin : z ⊓ y = x ⊓ y := le_antisymm (inf_le_inf u le_rfl) (le_inf l inf_le_right)
      have xmin : x ⊓ (z ⊔ y) = z := by rw [inf_sup_left, inf_eq_right.mpr u, sup_eq_left.mpr l]
      rw [zmin, e, (dif_chain (lo j) (hi j)).2.1] at a b
      rw [xmin, Pi.sup_apply, Pi.sup_apply, f, (dif_chain (lo j) (hi j)).2.2] at a' b'
      rw [← h.cost_chain hH o l u, pow_succ]
      constructor
      · exact (le_of_eq (by ring)).trans (add_le_add a a')
      · exact (add_le_add b b').trans (le_of_eq (by ring))
  constructor <;> apply dyadic (dif (x i) (y i)*c*(P.pace o x - P.pace o (x ⊓ y))) <;> intro n
  · linarith only [(sharp n).1]
  · change _ ≤ dif (y j) (x j) * c * _ + _
    linarith only [(sharp n).2]

omit h [Fintype I] [Fintype T] in
lemma swap (H) (o x y) : P.cost H o y x = P.cost H o x y := by
  unfold Projection.cost
  rw [inf_comm, inf_comm y x]

lemma cross (o) {i j} (hij : i ≠ j) (a b c d : Level A) :
    dif c d * P.jump o i a b ≤ r.R * (dif a b * P.jump o j c d) := by
  let x (k : I) := if k = i then a else if k = j then c ⊓ d else ⊥
  let y (k : I) := if k = i then a ⊓ b else if k = j then c else ⊥
  have hx : Spots i x y := by
    intro k hk
    by_cases l : k = j <;> simp [x,y,hk,l, Ne.symm hij]
  have hy : Spots j y x := by
    intro k hk
    by_cases l : k = i <;> simp [x,y,hk,l]
  have h1 := (h.sharp le_rfl o hij hx hy).1
  have h2 := (h.sharp le_rfl o hij.symm hy hx).2
  rw [swap, r.symm j i] at h2
  have h3 := h1.trans h2
  simp only [x,y, Ne.symm hij, ↓reduceIte, Projection.jump, dif_min, inf_left_idem] at h3
  apply le_of_mul_le_mul_right _ (r.pos i j)
  simp only [Projection.jump, dif_min]
  linarith only [h3]

omit h [Fintype I] [Fintype T] in
lemma top_dif : dif (⊤ : Level A) ⊥ = A.val := by simp [dif_min]

lemma compare [Nontrivial I] (o i j) (a b c d : Level A) :
    dif c d * P.jump o i a b ≤ r.R^2 * (dif a b * P.jump o j c d) := by
  by_cases hij : i ≠ j
  · refine (h.cross o hij a b c d).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (dif_nonneg ..) (h.jump_nonneg ..)))
    nlinarith [r.one_le]
  push Not at hij; subst j
  obtain ⟨k,hk⟩ := exists_ne i
  have h1 := mul_le_mul_of_nonneg_left (h.cross o hk.symm a b ⊤ ⊥) (dif_nonneg c d)
  have h2 := mul_le_mul_of_nonneg_left (h.cross o hk ⊤ ⊥ c d)
    (mul_nonneg r.Rpos.le (dif_nonneg a b))
  rw [top_dif] at h1 h2
  apply le_of_mul_le_mul_left _ A.pos
  linarith only [h1,h2]

end ReadsArc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
