module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Alignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Station
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy.Sonata

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}
variable {c : S.Center} {F : FieldOver R.toGround} {C : Scene S F}
    {t : Tag R.p F.K} {h : ∀ j, C.tag j = t}

open Clip MulOpposite
variable {L : Setting R} {O : Layer S} {T : Trait S} {M : Model O T} {u : EStamp M.gd}
   {z : unitBall F.K} {a : Reading L O} {y : M.space F.ring} {l : L.Stone} {x : C.Framed}

private lemma shifted (arr : M.Arrived a z x.pilot l y) (j : R.JAll) :
    M.Arrived a z (j⁻¹ • x).pilot (op j • l) y := by
  rw [Scene.Framed.pilot_smul, Model.Arrived, Reading.arrived_smul_iff,
      MulOpposite.op_inv, inv_smul_smul]
  exact arr

lemma aims {U : Set L.Stone} {dir : L.Compass} {k : ℕ} {D : ℝ}
    {ρ : Radio c M u k} (aligned : Aligned ρ a dir.aim)
    (fixed : Plaques.Fixed R.JBox U) {I W} (res : Residence c C t h I W) (hD : 0 ≤ D)
    (at_ : C.At (T.eval z)) (arr : M.Arrived a z x.pilot l y)
    (read : ∀ {r : F.ring}, r ≠ 0 → (u.ideal.val y ≤ Ideal.span {r} ↔
      -Real.log ‖r‖ ≤ c.toll C t h U D x.strings l)) :
    ρ.through.Aims I y (lens W (dir.roots U) D x.strings l) := by
  refine ticket fixed res hD read ?_
  intro r nz pos hr j target white
  let b : Buoy (-Real.log ‖r‖) r := ⟨nz,rfl,pos⟩
  have α : pegTag T c.peg (M.param.val y) = t.α := by
    have e : M.param.val y = z := Reading.Arrived.param arr
    rw [e, ←h c.peg]; exact (at_ c.peg).symm
  have mir := b.mirror aligned (shifted arr j) target hr white h α
  exact (b.passes_iff α ρ.through I hr).trans ((res.hit pos mir).trans (by
    rw [Scene.Framed.strings_smul]))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
