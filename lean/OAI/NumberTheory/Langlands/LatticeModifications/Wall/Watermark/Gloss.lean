module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb

/-!
# Testing boxes by the shear directly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open Shape _root_.CategoryTheory

def Pixel (S : Shape R) : Prop :=
  ∀ {F} {C : Scene S F} {d : S.Depths}, d.Native →
    ∀ {x y : C.Framed}, x.pilot.badge = y.pilot.badge →
      ∀ z : S.Rung → unitBall F.K, (∀ j, ‖z j‖ < 1) → x.data = y.data * rise z →
        (C.Near d x.strings y.strings ↔
          ∀ (i : R.I) (j : (S.profile i).SliceIdx), z (toRung ⟨i,j⟩) ≠ 0 →
            d i ((S.profile i).outIdx j.1) ≤ -Real.log ‖z (toRung ⟨i,j⟩)‖)

lemma small {F : FieldOver R.toGround} {z : R.meadow S.Rung F.ring}
    (hz : (R.meadow S.Rung).map F.red z = Axle.zero S) (j) :
    ‖(core.proj R.p _ (z j) : unitBall F.K)‖ < 1 := by
  have e : core.map R.p F.red (z j) = 0 := congrFun hz j
  have k := ConcreteCategory.congr_hom (core.map_proj R.p F.red) (z j)
  rw [ConcreteCategory.comp_apply,e, show core.proj R.p R.home 0 = 0 from map_zero
    (core.proj R.p _).hom] at k
  simpa using! F.residue_eq.mp k.symm
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
