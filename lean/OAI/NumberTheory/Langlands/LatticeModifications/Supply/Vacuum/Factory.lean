module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Room.Workshop
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Plan

/-!
# One-job data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {N : Ac.{0}} [Tensor N] in
/-- Everything needed on one positive test range. -/
structure Factory (T : Tray) (F : Face) (r : RateCard) (w : Weave N Badge) (c : Cost N)
    (j : Job) extends Room T F r (T.weaveBook w) c j.R' where
  stock : Stock T.badges c w
  swivel : Swivel (T.shelf F) r c w.b j
  small : toRoom.err ≤ j.e
  slack : (T.kit.tokens.slack : ℝ) ≤ 1
  ne : F.Nonempty
  sorted : r.Sorted T

namespace Factory

variable {N : Ac.{0}} [Tensor N] {T : Tray} {F : Face}
  {r : RateCard} {w : Weave N Badge} {c : Cost N} {j : Job}
variable {A X B Y C : Tokens} {m n : Marker}

variable (h : Factory T F r w c j) {R : ℝ}
include h

lemma hw : c.Workshop := h.stock.workshop
lemma meter : c.Meter := h.hw.toMeter

lemma multi (a : TestWord F T.kit R A m) (p : A.Plain) :
    (T.shelf F).Multi (T.base A) := by
  rw [p.base]
  exact ⟨p.badges h.names a.valid,h.ne,p.face a.fits a.supp,a.pay_slots.trans a.slots⟩

lemma unit (a : TestWord F T.kit R A m) (p : A.Plain) :
    r.unit (T.base A) = r.scale.unit m := by
  rw [p.base]; exact h.sorted.testWord h.names a p

lemma up (a : TestWord F T.kit j.R' A m) (p : A.Plain) :
    UpTo j.L (T.base A) := by
  rw [p.base]; exact a.pay_bound p (add_le_add le_rfl h.slack)

lemma fat (a : TestWord F T.kit R A m) (p : A.Plain) (g : Margin F j.d A) :
    Fat j.d (T.base A) := by
  intro s m
  obtain ⟨k,-,b⟩ := g s ((h.multi a p).slots ▸ m)
  rw [p.base]
  exact ⟨k,b.trans (Rat.cast_le.mpr (p.lower _))⟩

omit h in
lemma lags (a : TestWord F T.kit R A m) (p : A.Plain) (b : B.Fits F)
    (q : B.Plain) (e : T.kit.Before B m.word) :
    (T.shelf F).Lags (T.base B) (T.base A) := by
  rw [p.base,q.base]
  intro x t; obtain ⟨u,g,rfl⟩ := mem_image.mp t
  have s : u.slot ∈ m.slots := a.slots.symm ▸ b.1 u g
  exact ⟨_,(a.marked.pay s).1,rfl,Tray.lags_pay (e _ g _ (Marker.token_mem s))⟩

lemma rank_gain (a : TestWord F T.kit j.R' A m)
    (u : TestWord F T.kit j.R' C m) (e : C.width = A.width) :
    c.rank ((T.weaveBook w).v C) - c.rank ((T.weaveBook w).v A) ≤
      2 * (j.e*r.scale.unit m) := by
  rw [←mul_assoc]
  exact (h.change_rank a u e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.small (by norm_num)) (r.scale.unit_pos _).le)

lemma push (a : TestWord F T.kit j.R' A m)
    (u : TestWord F T.kit j.R' C m) (k : CatWords A B C)
    (p : Blank B ∨ C.Plain) :
    High c ((T.weaveBook w).mul A B C) (j.e*r.scale.unit m) :=
  (h.high a u k p).mono (mul_le_mul_of_nonneg_right h.small (r.scale.unit_pos _).le)

end Factory


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
