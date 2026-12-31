module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Cost
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBoundUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Paying a post
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse

variable {k : ℕ} {α : Type} {a : Regalia α}

lemma cost_normal {ι : Type} [Finite ι] {free : Set (ι → ℝ)} (a : Regalia α) (hg : a.Homog k)
    {x : α → MvPolynomial ι ℂ} (hx : ∀ i, Cost free 1 (x i) 1)
    {d} (hd : Cost free 1 d 1) :
    Cost free k (a.normal x d) (dot a.poly) := by
  let f : Option α → MvPolynomial ι ℂ := fun | some i => x i | none => d
  have H : ∀ i, Cost free 1 (f i) 1 := by rintro (_|i); exact hd; exact hx i
  exact cost_aeval _ hg H

namespace Post

lemma cost_nrm {P : Desk} (p : Post a P) (hg : a.Homog k) :
    Cost (Set.range p.h) k p.nrm (dot a.poly) :=
  cost_normal _ hg (fun i => Cost.dir (Set.mem_range_self i)) (.mono .zero zero_le_one)

lemma cost_shell {P : Desk} (p : Post a P) (hg : a.Homog k) :
    Cost (insert (P.v p.f) (Set.range p.h)) k p.shell (tag a k).c := by
  change Cost _ _ _ (2 * _)
  rw [two_mul]
  exact ((p.cost_nrm hg).subset (Set.subset_insert _ _)).sub
    (cost_normal _ hg (fun i => .dir (Or.inr (Set.mem_range_self i))) (.dir (Or.inl rfl)))

lemma fee_bound (a : Regalia α) : dot a.poly ≤ (tag a k).c := by
  change _ ≤ 2 * _
  rw [two_mul]
  exact le_add_of_nonneg_right (dot_nonneg _)

/-- It costs one fee to pay a post. -/
lemma Holds.cheap {σ : Type} {L : Lab σ} (d : Direction L)
    {p : Post a d.desk} {s} (H : p.Holds s) (hs : d.desk.Sound s)
    (hc : p.Covers) {r} (pos : 0 < r) {y} (nn : d.cone.NN y)
    (free : ∀ i, d.cone.Fits (r • p.h i) y)
    (pay : d.cone.Le (r • d.desk.v p.f) y) (hg : a.Homog k) :
    d.Cheap s (tag a k) r y := by
  refine ⟨hs,pos,nn,{p.f},Set.range p.h,?_,?_,?_⟩
  · have nrm := (p.cost_nrm hg).mono (fee_bound (k:=k) a)
    refine .cover ⟨_,List.mem_singleton.mpr rfl,hc⟩ ?_ ?_
    · exact .spend (Set.mem_singleton p.f)
        (.leaf nrm (H.win.mono (by simp)))
        (.leaf (p.cost_shell hg) (H.outer.mono (by simp)))
    · exact .leaf nrm (H.win.mono (by simp))
  · simpa using free
  · simpa using pay

end Post
end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
