module

public import OAI.NumberTheory.Langlands.LMS.Defs
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.LinearCombination

/-!
# Elementary grading witnesses

For pricing states, all we need from grading is an elementary lattice
certificate. On A+B we witness a point z as an "extension" of x by y
by cutting at a split point (a,b): meet is (x,b) and join is (a,y).
No adjunction machinery is needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B D E : Row C}

def Cut (h : Row.Same A B) (x : S A) (y : S B) (z : S h.sum) : Prop :=
  ∃ a b,
    z ⊓ S.sum h a b = S.sum h x b ∧
    z ⊔ S.sum h a b = S.sum h a y

namespace Cut

open Combinatorics.Langlands

variable {h : A.Same B} {x : S A} {y : S B} {z : S h.sum}

lemma split (h : A.Same B) (x : S A) (y : S B) : Cut h x y (S.sum h x y) :=
  ⟨x,y,inf_idem _,sup_idem _⟩

lemma move (c : Cut h x y z) (t : ℝ) : Cut h (shift x t) (shift y t) (shift z t) := by
  obtain ⟨a,b,lo,hi⟩ := c
  refine ⟨shift a t, shift b t, ?_, ?_⟩
  · rw [S.sum_shift, S.sum_shift, ← shift_inf, lo]
  · rw [S.sum_shift, S.sum_shift, ← shift_sup, hi]

lemma rank (c : Cut h x y z) : h.sum.dim * rk z = A.dim * rk x + B.dim * rk y := by
  obtain ⟨a,b,lo,hi⟩ := c
  have r := rk_sup_add_rk_inf z (S.sum h a b)
  rw [lo,hi] at r
  linear_combination S.rk_sum h a y + S.rk_sum h x b - S.rk_sum h a b - h.sum.dim * r

lemma gaps (c : Cut h x y z) (u : S A) (v : S B) :
    A.dim * gap x u + B.dim * gap y v ≤ h.sum.dim * gap z (S.sum h u v) := by
  obtain ⟨a,b,lo,hi⟩ := c
  have k := mul_le_mul_of_nonneg_left
    (gap_sup_add_gap_inf z (S.sum h a b) (S.sum h u v) (S.sum h a b)) h.sum.dim_pos.le
  rw [lo,hi,gap_self,add_zero, ← S.sum_sup, ← S.sum_inf,
    mul_add,S.gap_sum,S.gap_sum] at k
  refine le_trans ?_ k
  have m : gap y v ≤ gap y (v ⊔ b) + gap b (v ⊓ b) := by
    have g := gap_triangle y (v ⊔ b) v
    rw [sup_comm, gap_sup₂_eq, sup_comm] at g
    exact g.trans (add_le_add le_rfl (gap_anti_right inf_le_left _))
  have a0 := A.dim_pos.le
  have b0 := B.dim_pos.le
  have n : gap x u ≤ gap x (u ⊓ a) := gap_anti_right inf_le_left _
  linear_combination A.dim * n + A.dim * gap_nonneg a (u ⊔ a) + B.dim * m

lemma shear (x y : S A) :
    Cut .rfl (x ⊓ y) (x ⊔ y)
      (S.act (.shear .rfl (aid _)) (S.sum .rfl x y)) := by
  let h := Row.Same.refl A
  let e := Row.Iso.shear h (aid _)
  let w := S.sum h x y
  let z := S.act e w
  have rz : rk z = rk w := S.rk_act ..
  have d : h.sum.dim * gap z w = A.dim * gap x y := by
    rw [Row.dim_sum, ← S.gap_shear x y]
    change (_ + _) * _ = _ * (2 * gap z w)
    ring
  have fix (u v) (l : u ≤ v) : S.act e (S.sum h u v) = S.sum h u v :=
    (S.shear_sum_eq_iff u v).mpr l
  refine ⟨x,y, Eq.symm (eq_of_le_of_rk_ge ?_ ?_), eq_of_le_of_rk_ge ?_ ?_⟩
  · have lo := S.sum_mono h (inf_le_left (a := x) (b := y)) (le_refl y)
    exact le_inf ((fix _ _ inf_le_right).symm.le.trans (S.act_mono e lo)) lo
  · change rk (z ⊓ w) ≤ _
    apply (mul_le_mul_iff_right₀ h.sum.dim_pos).mp
    rw [S.rk_sum]
    have r : h.sum.dim * rk w = _ := S.rk_sum h x y
    rw [gap,gap,rz] at d
    linear_combination r - d
  · have hi := S.sum_mono h (le_refl x) (le_sup_right (a := x) (b := y))
    exact sup_le ((S.act_mono e hi).trans (fix _ _ le_sup_left).le) hi
  · change _ ≤ rk (z ⊔ w)
    apply (mul_le_mul_iff_right₀ h.sum.dim_pos).mp
    rw [S.rk_sum]
    have r : h.sum.dim * rk w = _ := S.rk_sum h x y
    rw [gap_eq,gap_eq] at d
    linear_combination -r - d

private lemma interval_right {y' : S B} (l : S.sum h x y ≤ z) (r : z ≤ S.sum h x y') :
    ∃ t, z = S.sum h x t := by
  have i := S.act_mono (.sumComm h) l
  have j := S.act_mono (.sumComm h) r
  rw [S.act_sumComm] at i j
  obtain ⟨t,e⟩ := S.sum_interval _ i j
  rw [← S.act_sumComm h] at e
  exact ⟨t, (S.act_injective _ e)⟩

lemma exists_window {u v} (l : S.sum h x y ≤ z) (r : z ≤ S.sum h u v) :
    ∃ a ∈ Set.Icc x u, ∃ b ∈ Set.Icc y v, Cut h a b z := by
  obtain ⟨i,j⟩ := (S.sum_le_sum _).mp (l.trans r)
  let w := S.sum h u y
  have ll : S.sum h x y ≤ z ⊓ w := le_inf l (S.sum_mono _ i le_rfl)
  have lr : z ⊓ w ≤ w := inf_le_right
  have rl : w ≤ z ⊔ w := le_sup_right
  have rr : z ⊔ w ≤ S.sum h u v := sup_le r (S.sum_mono _ le_rfl j)
  obtain ⟨a,ea⟩ := S.sum_interval _ ll lr
  obtain ⟨b,eb⟩ := interval_right rl rr
  rw [ea] at ll lr; rw [eb] at rl rr
  exact ⟨a, ⟨((S.sum_le_sum _).mp ll).1, ((S.sum_le_sum _).mp lr).1⟩,
         b, ⟨((S.sum_le_sum _).mp rl).2, ((S.sum_le_sum _).mp rr).2⟩,
         u,y, ea,eb⟩

private lemma unassoc (h : A.Same B) (k : B.Same D) (a : S A) (b : S B) (d : S D) :
    S.act (Row.Iso.sumAssoc h k).symm (S.sum (h.sumRight k) a (S.sum k b d)) =
      S.sum (h.sumLeft k) (S.sum h a b) d := by
  rw [← S.act_sumAssoc, S.act_symm_act]

private lemma cross (S : LMS C) (h : A.Same B) (k : B.Same D) :
    ∃ e : (h.sumRight k).sum.Iso (h.symm.sumRight (h.trans k)).sum,
      ∀ a b d, S.act e (S.sum (h.sumRight k) a (S.sum k b d)) =
        S.sum (h.symm.sumRight (h.trans k)) b (S.sum (h.trans k) a d) := by
  refine ⟨(Row.Iso.sumAssoc h k).symm.trans
    (((Row.Iso.sumComm h).sum (.refl D) (h.sumLeft k)).trans
      (.sumAssoc h.symm (h.trans k))), fun a b d ↦ ?_⟩
  rw [S.act_trans, S.act_trans, unassoc, S.act_sum,
    S.act_refl, S.act_sumComm, S.act_sumAssoc]

variable {k : D.Same E} {i : h.sum.Same k.sum} {j : A.Same D} {l : B.Same E} {m : j.sum.Same l.sum}

lemma shuffle (S : LMS C) (h : A.Same B) (k : D.Same E) (i : h.sum.Same k.sum)
    (j : A.Same D) (l : B.Same E) (m : j.sum.Same l.sum) :
    ∃ e : i.sum.Iso m.sum, ∀ a b d f,
      S.act e (S.sum i (S.sum h a b) (S.sum k d f)) =
        S.sum m (S.sum j a d) (S.sum l b f) := by
  let r := h.symm.trans j
  let s := r.sumRight k
  obtain ⟨e,p⟩ := cross S r k
  refine ⟨(Row.Iso.sumAssoc h s).trans
    (((Row.Iso.refl A).sum e (h.sumRight s)).trans
      (Row.Iso.sumAssoc j (r.symm.sumRight l)).symm), fun a b d f ↦ ?_⟩
  rw [S.act_trans, S.act_trans, S.act_sumAssoc, S.act_sum, p, S.act_refl, unassoc]

lemma sum {x' y' z'} (c : Cut h x y z) (c' : Cut k x' y' z')
    {e : i.sum.Iso m.sum} (p : ∀ a b d f,
      S.act e (S.sum i (S.sum h a b) (S.sum k d f)) =
        S.sum m (S.sum j a d) (S.sum l b f)) :
    Cut m (S.sum j x x') (S.sum l y y') (S.act e (S.sum i z z')) := by
  obtain ⟨a,b,w,u⟩ := c
  obtain ⟨a',b',w',u'⟩ := c'
  refine ⟨S.sum j a a', S.sum l b b', ?_,?_⟩
  · rw [← p, ← S.act_inf, ← S.sum_inf, w,w',p]
  · rw [← p, ← S.act_sup, ← S.sum_sup, u,u',p]

end Cut
end OAI.NumberTheory.Langlands.Rack
