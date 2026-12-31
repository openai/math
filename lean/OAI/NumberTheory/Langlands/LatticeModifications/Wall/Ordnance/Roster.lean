module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Move

/-!
# Chamber testers form a rich battalion (actual branch testers; no window)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab

namespace Ordnance
variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type}

@[implicit_reducible]
def roster (A : Ordnance S) (d : Dial S σ) : Counter.Battalion S σ where
  I := A.Rig
  q X := (A.chamber d).q X.cell
  moves _ _ := Set.range Rig.Arrow.transplant

def Rig.Arrow.parade (d : Dial S σ) {X Y : A.Rig} (a : X.Arrow Y) :
    (A.roster d).Move X Y := ⟨a.transplant, a, rfl⟩

variable {d : Dial S σ}

lemma on_parade {X Y : A.Rig} (f : (A.roster d).Move X Y) :
    ∃ a : X.Arrow Y, a.parade d = f := by
  obtain ⟨_,a,rfl⟩ := f
  exact ⟨a,rfl⟩

lemma roster_rich [Finite σ] (b : A.Body) (h : d.Valid) :
    (A.roster d).Rich where
  sees X := (b.day X.cell).sees
  nice := by
    rintro _ _ _ ⟨a,rfl⟩
    exact ⟨b.ok a.cell, fun w => ((chamber_valid b h).pull a.cell True.intro w).symm⟩
  id X := ⟨.refl _,Rig.Arrow.transplant_refl⟩
  comp := by
    rintro _ _ _ _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
    exact ⟨_,f.transplant_trans g⟩
  healthy X := (chamber_valid b h).healthy b True.intro
  floor X :=
    let day := b.day X.cell
    ⟨day.chart,day.airy,day.tiled,day.flat⟩
  tiny := by
    intro X J hj
    obtain ⟨Y,a,e,c,_,pair⟩ := b.tiny X.cell J hj
    let f := a.rig X.r X.r (by rw [e]; exact .refl _)
    exact ⟨Y.rig X.r, f.transplant, ⟨f,rfl⟩,RealCoeff.of c,pair⟩
  meets := by
    intro X _ _ hd he
    obtain ⟨Y,_,⟨a,e,rfl⟩,parts⟩ := (b.policy X.cell.holds).split X.cell hd he
    let f := a.rig X.r X.r (by rw [e]; exact .refl _)
    exact ⟨Y.rig X.r,f.transplant,⟨f,rfl⟩,parts⟩
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
