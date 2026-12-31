module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat
public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

namespace Slat

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable (C : Ac) [Abel C] [TauDepth C] [Measured C] (w : ℝ)
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

def sub : AF (FB C) (Slat C w) := (sti C w).lift (win w) (fun _ => (len C).flat_win ..)

local notation "one" => TFun.id (Slat C w)
local notation "s" => sub C w

def screen : TFun (FB C) (Slat C w) where
  toAF := s
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat f g := (one).mul_nat ((s).map f) ((s).map g)
  assoc X Y Z := (one).assoc (s X) (s Y) (s Z)
  braid X Y := (one).braid (s X) (s Y)
  lunit X := (one).lunit (s X)
  runit X := (one).runit (s X)

variable {C w}

/-- Integral physical battery size. -/
def size (E : FB C) := len C (win 1 E)

theorem clear (hw : 0 < w) (E : FB C) : rank (screen C w E) = size E := by
  change (len C).profile (win w E) 0 = _
  rw [Length.profile_win, max_self, ite_eq_left hw]
  rfl

end Slat
end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
