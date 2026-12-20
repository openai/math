/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Bit
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.SQ.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
set_option synthInstance.maxSize 4096


open Igneous Classical

@[internal] def dye (z : Archive) (P : z.main.mat) : z.main.branch :=
  ★[j := z.job, I := (1 : z.main.mat)](fun σ => if Sign.bit j σ then P else I)

namespace Dye

variable {z : Archive} {P : z.main.mat}

structure Ok (z : Archive) (P : z.main.mat) : Prop where
  ok : z.main.OK P
  ht : z.main.ht P = 0

theorem one (z : Archive) : dye z 1 = 1 := by standardize; funext; simp

theorem mul (z : Archive) (P Q) : dye z P * dye z Q = dye z (P*Q) := by
  let h := z.main.finite
  standardize with h
  funext σ
  classical
  simp
  split <;> simp

namespace Ok
variable (h : Ok z P)
include h

theorem branch : z.main.OkB (dye z P) := by
  have a := h.ok
  have b := z.main.ok_one
  standardize with a b
  intro
  dsimp only
  split <;> assumption


theorem branch_ht : z.main.htB (dye z P) = 0 := by
  have hn : (z.main.n : ℝˢ) ≠ 0 := by trop
  have a := h.ht
  have b := z.main.ht_one
  standardize with hn a b
  rw [div_eq_zero_iff] at a b
  simp [apply_ite rowHt, a.resolve_right hn, b.resolve_right hn]

theorem cheap : z.main.CheapB (dye z P) := by
  trop only [z.main.priceB_le h.branch, h.branch_ht]

variable [PlaceAPI]

theorem route (k : SQ.Setup z.main) (s) :
    z.main.Route s k.coat k.coat (dye z P) := by
  refine k.route_coat h.branch (z.main.flies_coherent (h.branch.okLocal _) ?_ le_rfl le_rfl s)
  standardize
  intro v g σ hi
  simp [Sign.mul, Sign.inertia _ v g hi]

theorem flies {p} (hp : ¬ z.k.Ram p) (s) (m) :
    z.main.FliesB s p m m (dye z P) :=
  z.main.flies_coherent (h.branch.okLocal _) (z.main.coherent_unram hp _) le_rfl le_rfl s

theorem bill (k : SQ.Setup z.main) {s} (hs : Slot.Mod z.main.u s) :
    (k.body s 0).Budget z.main.u (k.body s 0) (z.main.br s (dye z P)) (6*z.main.tax s) :=
  k.slot_br hs (by trop) (by trop) k.ready_coat k.ready_coat h.branch
    (by trop only [h.branch_ht]) (h.route k s)

end Ok
end Dye
end OAI.NumberTheory.RankCircuits.Collision
