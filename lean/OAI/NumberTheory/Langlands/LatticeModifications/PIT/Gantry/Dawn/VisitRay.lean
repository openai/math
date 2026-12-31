module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LoginProof

/-! # Ray of a dawning booth -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Gantry.Dawn

open Cuisine.Quest

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {s : Station I} {D E ι κ : Type}
    [AddCommGroup D] [AddCommGroup E]
    {h : Heading D ι} {k : Heading E κ} {v : Viewer M} {o : Office M E}
    (z : Dawn s h k v o) {c : Curtain o.lamp v.lamp} (g : Glass s.U c)

variable {p : Sheet M.N D} {q : Sheet M.N E}
include z

lemma ray
    (a : Visit (R := M.R) (v.gate s h) (o.gate s k) 0 p (p.relabel 0)) :
    Ray g (o.rate (p.relabel 0)) p.box where
  fits := z.clear.glass.ok _ (z.clear.bounded a.left)
  good := (z.reg.rules a.right).good
  high := z.high_room a.right rfl
  low := z.low_room a.right rfl

lemma ray_iso
    (a : Visit (R := M.R) (v.gate s h) (o.gate s k) 0 p (p.relabel 0)) :
    (z.ray g a).iso = ((z.loginWith g.down).iso a).symm :=
  rfl
lemma visited
    {t : Entry I E}
    (a : Visit (R := M.R) (v.gate s h) (o.gate s k) 0 p ⟨p.box,t⟩) :
    ∃ r : Ray g (o.rate ⟨p.box,t⟩) p.box,
      r.iso = ((z.loginWith g.down).iso a).symm := by
  have e : (p.relabel (0 : D →+ E)).tag = t := congrArg Sheet.tag a.rename
  subst t
  exact ⟨_, z.ray_iso g a⟩
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Gantry.Dawn
