module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Pennant.PennantLift
public import OAI.NumberTheory.Langlands.TensorMeasured

/-! Slot raw and pennant grid. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


structure Glitter (X Y : C) where
  post : Pennant X Y
  pre : Grid Addr X
  hit (i u f) : post.on.incl i ≫ₐ pre.move u f = post.g.move u f ≫ₐ post.on.incl i

namespace Glitter

section
omit [Measured C] [Abel C]
variable (g : Glitter X Y)

@[instance_reducible] def tile : Tile Probe X := ⟨raw,g.pre⟩

variable {N : Ac.{0}} [Space N]

@[instance_reducible] def map (F : AF C N) (h : Linear F) : Glitter (F X) (F Y) where
  post := ⟨(F.mapBipro g.post.on.data).toOn,g.post.g.map F h⟩
  pre := g.pre.map F h
  hit i u f := by
    change F.map (g.post.on.incl i) ≫ₐ _ = (g.post.g.map F h).move u f ≫ₐ F.map (g.post.on.incl i)
    rw [Grid.map_move,Grid.map_move,← F.map_seq, g.hit,F.map_seq]

omit [TorsionLaws] [UnaryLaws] in
lemma enter (F : AF C N) (h : Linear F) :
    (g.map F h).post.enter = F.map g.post.enter := by
  simp [Pennant.enter,Pennant.insert]
  rfl


end

variable [Tensor C] [SpaceTensor C] [TensorMeasured C]

omit [Division] [Phases] [TorsionData] [TorsionLaws] [PhaseLaws] [UnaryLaws] in
lemma create {W : Bank C} (hw : W.Deep) :
    ∃ (X Y : C) (g : Glitter X Y), 0 < len C X ∧ W.backs g.pre := by
  obtain ⟨Z,c,hZ,hc⟩ := hw.grid D zero_lt_one
  let a := fun _ : Bool => tUnit C
  let x := c.map _ (linear_tLeft (bipro a))
  let y := c.map _ (linear_tLeft (tUnit C))
  let post : Pennant _ _ := ⟨((tRight Z).mapBipro (biproData a)).toOn, y⟩
  refine ⟨_,_,⟨post,x,?_⟩,?_,hw.amp hc _⟩
  · intro i u f
    change bipro.incl a i ▷ₐ Z ≫ₐ x.move u f = y.move u f ≫ₐ bipro.incl a i ▷ₐ Z
    simp only [x,y,Grid.map_move]
    change _ ≫ₐ _ ◁ₐ _ = _ ◁ₐ _ ≫ₐ _
    rw [tMap_seq_tMap,tMap_seq_tMap]; simp

  · change 0 < len C (bipro a ⊗ₒ Z)
    simp [Length.apply_bipro,a,hZ]

end Glitter


end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
