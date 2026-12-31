module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Flint
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Redeems.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeFire

/-! # Freight cubes redeem joint claims -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open PIT LongBridge Filter Cache.Freight Fissure Supply

variable {I : Type} {M : Machine I} {p : Lamps M}

section Cube
variable (s : Batch M.N) (v : Grain M.N) (x y : Batch M.N)

private theorem rewinds_gain (i : I) :
    M.Rewinds i _ _ _ (gain s v (M.value y) x i).hom := by
  apply M.rewinds_of_reel i _ ((sling s v (M.value y) x).val i)
  rw [gain_reel]
  exact M.rewinds_extend _ _ _

theorem redeemsX (U) :
    Redeems (a := stack s v.box x) (b := y) (rev := false)
      U (cube true y s v x) :=
  .of_forall fun i => ⟨_, rewinds_gain s v x y i, cube_fire true y i s v x⟩

theorem redeemsY (U) :
    Redeems (a := stack s v.box x) (b := y) (rev := true)
      U (cube false y s v x) :=
  .of_forall fun i => ⟨_, rewinds_gain s v x y i, cube_fire false y i s v x⟩
end Cube
variable [Serre.Available.{0}]
variable {s : PIT.Station I} {w : Qty} {slots : Finset ℕ} {a b q : Batch M.N}
  {rev : Bool} {f : Tape M q (mixed a b rev)}
variable {v z : Vault p}

theorem pint
    (g : Stock s p slots) (x : Crossing s w slots a b rev)
    (r : Redeems s.U f)
    (m : ∀ k, Mercy s w slots (z k) (v k))
    (l : Receipts.Valid s.U (Office.forms M q))
    (u : Receipts.Valid s.U (Office.forms M (mixed a b rev))) :
    Flint v z s.U f where
  invertible := (wheel s.U p).map_isIso (r.iso g x)
  matchCut k := by
    obtain ⟨i,j⟩ := r.claims g x (m k) _ _ l u
    exact ((wheel s.U p).fuse.cut_push _ _).symm.trans
      (le_antisymm ((haze.cut_le ..).mpr j) ((haze.cut_le ..).mpr i))

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
