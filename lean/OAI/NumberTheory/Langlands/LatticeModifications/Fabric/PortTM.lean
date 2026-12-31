module

public import OAI.NumberTheory.Langlands.ImageTensor
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.TFun

/-!
# Image tensor through a porthole
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Tensor C] [Tensor D]
  {X Y Z : K}

private theorem decomp {X' Y' : K} (f : Mor X X') (g : Mor Y Y') :
    f ⊗ₐ g = f ▷ₐ Y ≫ₐ (tBraid X' Y).hom ≫ₐ g ▷ₐ X' ≫ₐ (tBraid Y' X').hom := by
  rw [tBraid_nat, ← Mor.seq_assoc (tBraid ..).hom, tSymmetry, Mor.aid_seq, wr_seq_wl]

theorem tm_decomp (G : TFun K D) {X' Y' : K} (f : Mor (G X) (G X')) (g : Mor (G Y) (G Y')) :
    G.tm f g = G.tm f (aid _) ≫ₐ G.map (tBraid X' Y).hom ≫ₐ
      G.tm g (aid _) ≫ₐ G.map (tBraid Y' X').hom := by
  let := G.imageTensor
  exact @decomp G.toAF.Image _ X Y X' Y' f g

variable {E : Ac.{0}} [Abel E] [Measured E]
  (G : TFun K D) {V : AF D E} (p : Porthole V)

theorem tm_wr (f : Mor (G X) (G Y)) (Z : K) :
    V.map (G.tm f (aid (G Z))) = (p.pull G).active.wr (V.map f) Z := by
  apply (V.map_isIso (G.mul X Z).hom_isIso).cancel_left.mp
  rw [← V.map_seq, G.mul_tm, V.map_seq]
  exact (congrArg (· ≫ₐ _) (p.active.wr_passive f (G Z)).symm).trans (p.pull_wr ..)

def clearPort (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C] : Porthole (AF.id C) where
  ten := TensorPP.ofCategory C
  W := 1
  pos := zero_lt_one
  unit := len_tUnit C
  sz {X} s Y := by
    change rk ((WireSys.ofCategory C).ten.cyl Y (X := X) s) = _
    rw [(WireSys.ofCategory C).rk_cyl, WireSys.mass_ofCategory, div_one]
    rfl

def sourcePort (F : TFun K C) [Abel C] [Measured C] [TensorMeasured C] : Porthole F.toAF :=
  (clearPort C).pull F

theorem tm_left (F : TFun K C) [Abel C] [Measured C] [TensorMeasured C] (f : Mor (F X) (F Y)) (Z : K) :
    F.tm f (aid (F Z)) = (sourcePort F).active.wr f Z :=
  tm_wr F (clearPort C) f Z

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
