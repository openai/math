module

public import OAI.NumberTheory.RankCircuits.Freeze.Torch
public import OAI.NumberTheory.RankCircuits.Archive.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square


variable {E : Env}

namespace Keys
variable {J : Job E} {L : Type*} (A : Action J L) (I : Type*)

def wind : Action J (L × I) where
  go z i := (A.go z i.1, i.2)
  color _ := ()
  zero _ := by rw [A.zero]
  add _ _ _ := by rw [A.add]
  inv _ _ := rfl

theorem mat_wind (f : Board J → J.K) :
    mat (wind A I) f = Pas.strand I (mat A f) := by
  classical
  rw [mat_eq,mat_eq]
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Pas.strand_apply]
  by_cases h : u = v <;> simp [Spectral.Shift.mat,wind,h]

end Keys
namespace Console
variable {L : Obj} (A : Console E L)

@[internal] def wind (I : Obj) : Console E (L ×ᵢ I) := ★(Keys.wind A I)

theorem mat_wind (I : Obj) (f : Wave E) :
    (A.wind I).mat f = (field E).strand I (A.mat f) := by
  standardize; apply Keys.mat_wind

theorem cast_const (I : Obj) (f : Wave E) :
    A.cast (iconst I f) = (field E).ditto I (A.mat f) := by standardize; rfl
end Console

variable {z : Archive}

/-- Make a Torch from an Actor console. -/
def spool (l : Level) (A : Console z.E (Actor z.E)) : Torch z where
  level := l
  keys := (A.wind _).wind _

@[internal] def sky (A : ActorMat z.E) : z.main.mat := z.mainLift (awaken z.E A)

theorem sky_clone : NF.Clones (sky (z:=z)) :=
  z.mainLift_clone.comp (awaken_clone z.E)

theorem spool_vertical (l : Level) (A : Console z.E (Actor z.E)) (f : Wave z.E) :
    (spool (z:=z) l A).vertical (iconst _ f) = sky (A.mat f) := by
  rw [Torch.vertical,Console.cast_const]
  unfold spool
  simp only [Console.mat_wind]
  rfl

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
