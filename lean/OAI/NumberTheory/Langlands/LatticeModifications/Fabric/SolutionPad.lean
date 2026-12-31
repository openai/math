module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.SliceRank
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Stability of the signed cut under padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

/-- Solution via row projector. -/
def kernelSolution (T : WireSys N) (p : Slice X) (d : Mor X Y) (r : Slice Y) :=
  solution T p (d ≫ₐ r.proj)

theorem kernelSolution_eq (T : WireSys N) (p : Slice X) (d : Mor X Y) {r : Slice Y}
    (hs : r.Split) :
    kernelSolution T p d r = solution T p (d ≫ₐ r.down) := by
  have inj : T.pre r.up ⊥ = ⊥ := by
    apply bot_unique
    calc
      _ ≤ T.pre r.up (T.pre r.down ⊥) := T.pre_mono _ bot_le
      _ = ⊥ := by rw [← T.pre_seq, hs, T.pre_aid]
  unfold kernelSolution solution
  unfold Slice.proj
  rw [← Mor.seq_assoc, T.pre_seq, inj]

variable {X' Y' : N} {p : Slice X} {r : Slice Y} {d : Mor X Y}
  {p' : Slice X'} {r' : Slice Y'} {d' : Mor X' Y'}

theorem kernelSolution_pad (T : WireSys N) (i : IsoA (X ⊗ₒ Z) X') (j : IsoA (Y ⊗ₒ Z) Y')
    (hp : p.proj ▷ₐ Z ≫ₐ i.hom = i.hom ≫ₐ p'.proj)
    (hr : r.proj ▷ₐ Z ≫ₐ j.hom = j.hom ≫ₐ r'.proj)
    (hd : d ▷ₐ Z ≫ₐ j.hom = i.hom ≫ₐ d') :
    T.map i.hom (T.ten.cyl Z (kernelSolution T p d r)) =
      kernelSolution T p' d' r' := by
  have hmix : (d ≫ₐ r.proj) ▷ₐ Z ≫ₐ j.hom = i.hom ≫ₐ d' ≫ₐ r'.proj := by
    rw [wr_seq, Mor.seq_assoc, hr, ← Mor.seq_assoc, hd, Mor.seq_assoc]
  unfold kernelSolution solution
  rw [T.ten.cyl_inf, T.ten.cyl_map, T.ten.cyl_top, T.ten.cyl_pre, T.ten.cyl_bot,
    T.map_hom_inf, T.map_hom_map i i hp, T.map_hom_pre i j hmix, T.map_bot, T.map_hom_top]

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
