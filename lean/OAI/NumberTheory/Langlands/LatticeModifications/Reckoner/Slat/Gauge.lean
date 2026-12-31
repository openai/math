module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.Sec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

namespace Slat

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable (C : Ac) [Abel C] [TauDepth C] [Measured C] (w : ℝ)
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

local notation "one" => STFun.id C

def see : STFun (Slat C w) C where
  toAF := bare
  mul _ _ := IsoA.refl _
  mul_nat f g := (one).mul_nat (bare.map f) (bare.map g)
  assoc X Y Z := (one).assoc (bare X) (bare Y) (bare Z)
  braid X Y := (one).braid (bare X) (bare Y)

variable {C w}

theorem unit_rank (hw : 0 < w) : rank (tUnit (Slat C w)) = 1 := by
  change rank (screen C w (winUnit C)) = _
  rw [clear hw]
  obtain ⟨e⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (evalLaw C)
  unfold size
  rw [← evlen_eq_scalar e]
  exact TailTensor.evlen_unit e

theorem rank_spec : Spigot.IsRank (rank (C := C) (w := w)) where
  nonneg X := (len C).profile_nonneg (bare X) 0
  iso e := (len C).profile_iso (bare.iso e) 0
  bip X Y := (len C).profile_bip (bare X) (bare Y) 0
  tensor X Y := ProfileTensor.profile_tensor (bare X) (bare Y) 0

theorem h_eq (X : Slat C w) (t : ℝ) :
    (len C).h (see C w X) t = max (min t w) 0 * rank X := (flat X).linear_profile t

variable (C)

def gadget (hw : 0 < w) : Gadget (Slat C w) C where
  rank := rank
  isRank := rank_spec
  unit_rank := unit_rank hw
  W := w
  pos := hw
  ev := see C w
  killed X := (flat X).killed
  h := h_eq

end Slat
end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
