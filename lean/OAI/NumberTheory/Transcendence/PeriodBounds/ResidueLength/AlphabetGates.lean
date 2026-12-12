module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.NewRegisters
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StabilizationTests
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities

/-!
# Old and young alphabet gates for the recentering calculation

Apply Crew (RecenteringSystem) in the room of MetricCompletion, to use mixed registers.
Following MetricCompletion.Flask conventions; see also credits in RecenteringSystem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT RecenteringSystem
open scoped Alphabet NNReal

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]
  [Fact (FlagTests.FlagTemplateLaws F.C)] (X : Type) [Alphabet X]

def tileRay : Ray (F.room (F.fresh X)) where
  path t := F.tile X 0 t
  speed := √(width X)
  dist_eq s t := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [dist_tile_sq _ _ s.coe_nonneg t.coe_nonneg, mul_pow, NNReal.dist_eq,
        sq_abs, Real.sq_sqrt (width_nonneg X)]
    simp

variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

def duplex : RecenteringSystem where
  Reg := Reel F.sea.Reg
  Late := F.room
  old X _ := F.old X
  young X _ := F.fresh X
  oldPerm e := F.oldMap e
  youngPerm e := F.freshMap e
  oldZip X Y _ _ := F.oldZip X Y
  youngZip X Y _ _ := F.freshZip X Y
  key X _ _ := F.oldTileKey X X Equiv.addLeft
  ancLine X _ := F.beamLine X
  gold X _ := F.tileRay X
  ancSpeed _ _ := rfl
  goldSpeed _ _ := rfl

def clasp : F.duplex.NewRegisterAction where
  nil := F.cool.wrap.nil
  map_id := F.cool.wrap.map_id
  map_symm := F.cool.wrap.map_symm
  map_trans := F.cool.wrap.map_trans
  map_par := F.cool.wrap.map_par
  map_swap := F.cool.wrap.map_swap
  map_assoc := F.cool.wrap.map_assoc
  map_left := F.cool.wrap.map_left
  map_right := F.cool.wrap.map_right
  map_shuttle := F.cool.wrap.map_shuttle

variable [AddCommGroup X]
local notation "B" => F.duplex

lemma key_js : j₃ B X ⨟ S B X = S B X ⨟ j₃ B X := by
  sea_gate (n,i)
  intros; rfl

lemma key_ju : j₃ B X ⨟ U B X = U B X ⨟ L B X ⨟ j₃ B X := by
  sea_gate (n,i)
  rintro _ ⟨⟨y,x⟩,u⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext k
  change x k + y k = x k - u k + (u k + y k)
  abel

lemma key_sl : S B X ⨟ L B X = L B X ⨟ S B X ⨟ j₃ B X := by
  sea_gate (n,i)
  rintro _ ⟨⟨y,x⟩,u⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext k
  change (u k - - x k) + y k = x k + (u k + y k)
  abel

lemma key_usu : U B X ⨟ S B X ⨟ U B X =
    idG ⨷ F.duplex.oldPerm (Equiv.neg X) ⨟ changeG B X := by
  sea_gate (n,i)
  rintro _ ⟨⟨y,x⟩,u⟩
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext k
    change x k - u k - (u k - -(x k-u k)) = -u k
    abel
  · funext k
    change u k - -(x k-u k) = x k
    abel

lemma key_zip (Y : Type) [Alphabet Y] [AddCommGroup Y] :
    (B).weave ((B).oldZip X Y) ((B).youngZip X Y) ⨟ g B (X × Y) =
      g B X ⨷ g B Y ⨟ (B).weave ((B).youngZip X Y) ((B).oldZip X Y) := by
  sea_gate (n,i)
  intros; rfl

lemma key_equiv (Y : Type) [Alphabet Y] [AddCommGroup Y] (e : X ≃+ Y) :
    g B X ⨟ (B).both e.toEquiv =
      (B).oldPerm e.toEquiv ⨷ (B).youngPerm e.toEquiv ⨟ g B Y := by
  sea_gate (n,i)
  rintro _ ⟨x,y⟩
  refine Prod.ext ?_ rfl
  funext k
  exact e.map_add (x k) (y k)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
