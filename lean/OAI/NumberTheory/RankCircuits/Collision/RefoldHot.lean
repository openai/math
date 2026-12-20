/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Refold
public import OAI.NumberTheory.RankCircuits.Square.STA.Fork

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square
namespace Piece

variable {z : Station} {t s : Slot} (h : Piece z t s) {p : HPrime} (hp : z.Has p)
include h hp

def addY : z.Y t p .canon ⟶ₕ z.Y s p .canon :=
  (z.resY s t p .canon).epiDesc _ (z.resY_surj_canon h.live h.le hp)
    (z.ker_resY h.live h.le hp z.valid_canon h.thick).le

lemma sliceY :
    (h.addY hp).comp (z.resY s t p .canon) =
      (z.radY s p .canon).slice t.a t.b := by
  ext; simp [addY]

lemma undoY : (z.resY s t p .canon).comp (h.addY hp) = Hom.id _ := by
  apply cancel_surj (z.resY_surj_canon h.live h.le hp)
  rw [Hom.comp_assoc,h.sliceY,z.resY_slice h.live h.le hp z.valid_canon,Hom.id_comp]

lemma inc_spec :
    (z.home t .canon).Spec (z.home s .canon) p h.inc (h.addY hp) := by
  apply (z.home_spec_res h.live h.le hp z.valid_canon).via_epi
    (z.resY_surj_canon h.live h.le hp)
  rw [h.inc_res,h.sliceY]
  exact (z.home_spec_rad h.live hp z.valid_canon t.b).sub (z.home_spec_rad h.live hp z.valid_canon t.a)

end Piece
end OAI.NumberTheory.RankCircuits.Collision
