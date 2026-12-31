module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat.Gauge
public import OAI.NumberTheory.Langlands.CubeRotor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

namespace Slat

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable (C : Ac) [Abel C] [TauDepth C] [Measured C] (w : ℝ)
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

open Depths.Win

def pulley : ActionA (Depths.Win C w) (Slat C w) where
  obj X Y := ⟨incl X ⊗ₒ bare Y, (killed X).tensor_right _⟩
  map f g := Win.liftMap (incl.map f ⊗ₐ bare.map g)
  map_aid X Y := tMap_aid (incl X) (bare Y)
  map_seq f v g t := tMap_seq (incl.map f) (incl.map v) (bare.map g) (bare.map t)
  add_map f v g := add_tMap (incl.map f) (incl.map v) (bare.map g)
  map_add f g v := tMap_add (incl.map f) (bare.map g) (bare.map v)
  assoc X Y Z := Win.liftIso (tAssoc (incl X) (bare Y) (bare Z))
  assoc_nat f g h := tAssoc_nat (incl.map f) (bare.map g) (bare.map h)
  unit X := Win.liftIso (rise X)
  unit_nat f := rise_nat (incl.map f)

variable {w}

theorem pulley_spec (hw : 0 < w) : (pulley C w).RotorSpec rank (len _) where
  rank := rank_spec
  coherent := {
    pentagon X Y Z T := tPentagon (incl X) (bare Y) (bare Z) (bare T)
    triangle X Y := triangle X (thin Y)
  }
  right_exact E := by
    intro X Y Z f g h
    have k := (gadget C hw).whisker_short (incl_exact C w h) (killed Y) E
    exact ⟨k.monic, k.exact, k.epic⟩
  len X Y := (gadget C hw).len_tensor (killed X) Y

private theorem by_iso {D E : Ac} [QLinear D] (F : AF D E)
    (X : D) {Y : E} (e : IsoA (F X) Y)
    (n : ℕ) (hn : 0 < n) : (n • aid Y).IsIso := by
  let q := (Mor.preHom e.inv).comp ((Mor.postHom e.hom).comp (F.mapHom X X))
  have h : q (aid X) = aid Y := by
    change e.inv ≫ₐ F.map (aid X) ≫ₐ e.hom = _
    rw [F.map_aid, Mor.aid_seq, IsoA.inv_hom]
  rw [← h, ← map_nsmul]
  exact e.inv_isIso.seq
    ((F.map_isIso (QLinear.isIso_nsmul_aid X n hn)).seq e.hom_isIso)

/-- Q-linearity passed to module category, even via a second tensor category. -/
theorem q_given {N M D : Ac} [Tensor N] [Tensor M] [QLinear N]
    (F : TFun N M) (R : ActionA D M) : QLinear D where
  isIso_nsmul_aid X := by
    let J := R.left X
    exact by_iso (F.toAF.seq J) (tUnit N)
      ((J.iso F.unit.symm).trans (R.unit X))

end Slat
end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
