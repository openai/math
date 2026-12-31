module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.WT
public import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Weight meter from a tensor functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open CategoryTheory.Langlands

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Tensor C] [Tensor D]
  {F : TFun K C} {G : TFun K D} {X Y Z : K}

open Supply ActionA
variable (F)

private def moduleData :
    ModData (.regular K) ((regular C).restrict F) F.toAF where
  move := F.mul
  natural := F.mul_nat
  assoc X Y Z := by
    change (_ ⊗ₐ F.map (aid Z)) ≫ₐ _ ≫ₐ _ =
      ((tAssoc _ _ _).hom ≫ₐ _ ◁ₐ (F.mul Y Z).hom) ≫ₐ _
    erw [F.map_aid, Mor.seq_assoc]
    exact F.assoc X Y Z
  unit X := by
    change (F.mul X _).hom ≫ₐ F.map (tRUnit X).hom =
      _ ◁ₐ F.unit.inv ≫ₐ (tRUnit (F X)).hom
    rw [← F.runit, ← Mor.seq_assoc, ← wl_seq, F.unit.inv_hom, tMap_aid, Mor.aid_seq]

variable [Abel C] [Measured C] [TensorMeasured C]

theorem mass_len (X : K) : F.wireSys.mass X = len C (F X) :=
  WireSys.mass_ofCategory C (F X)

theorem cost_len (f : Mor X Y) :
    (weight F.wireSys).cost f = (len C).rk (F.map f) :=
  congrArg (len C).sb (F.map f).push_top

theorem mass_rank : Spigot.IsRank F.wireSys.mass where
  nonneg := F.wireSys.mass_nonneg
  iso i := by rw [mass_len, mass_len]; exact (len C).iso (F.iso i)
  bip X Y := by rw [mass_len, mass_len, mass_len, (len C).iso (F.bipIso ..), Length.bip]
  tensor := F.wireSys.mass_tensor

theorem wire_meter : (weight F.wireSys).Meter where
  rank_unit := F.wireSys.mass_unit
  reads := ⟨{
    C := C
    ℓ := len C
    eval := F.toAF
    rank := mass_len F
    cost := cost_len F
    S := (regular C).restrict F
    moduleData := moduleData F
    spec := {
      rank := mass_rank F
      coherent := (regular_coherent C).restrict F
      right_exact := fun Y => by
        intro _ _ _ _ _ h
        erw [restrict_right_map, restrict_right_map]
        exact tRight_exact (F Y) h
      len := fun X Y => by
        change len C (X ⊗ₒ F Y) = len C X * F.wireSys.mass Y
        rw [len_tObj, mass_len]
    }
  }⟩

theorem wire_strict (h : F.toAF.Faithful) : (weight F.wireSys).Strict where
  toMeter := wire_meter F
  detects f hf := by
    apply h
    rw [F.map_zero, ← (len_faithful C).rk_eq_zero, ← cost_len]
    exact hf

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
