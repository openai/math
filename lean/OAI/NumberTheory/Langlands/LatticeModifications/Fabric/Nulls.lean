module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Quotient
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.CutsBlock
import OAI.NumberTheory.Langlands.CutsFinite
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Unpacking row kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {ι : Type} [Fintype ι]
variable (T)

theorem null_array {Y : ι → N} (f : Mor X (bipro Y)) :
    T.pre f ⊥ = Finset.univ.inf fun i => T.pre (f ≫ₐ bipro.proj _ i) ⊥ := by
  simp only [T.pre_seq, ← T.pre_finset_inf]
  exact congrArg (T.pre f) (T.block_bot (biproData Y)).symm

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}
variable (g : Chart m H) (D : Finset Badges)

theorem null_term (A : Badges) :
    T.pre (g.termπ A D) ⊥ = (T.pull H).ten.cyl (m.car D) (core g T A) := by
  change T.pre ((H.mul ..).inv ≫ₐ (g.π A) ▷ₐ H (m.car D)) ⊥ =
    T.map (H.mul ..).hom (T.ten.cyl _ (T.pre (g.π A) ⊥))
  erw [T.pre_seq, T.map_hom, T.ten.cyl_pre, T.ten.cyl_bot]

theorem null_terms (A : ι → Badges) :
    T.pre (g.termsπ D A) ⊥ = Finset.univ.inf fun i =>
      (T.pull H).pre (bipro.proj _ i) ((T.pull H).ten.cyl (m.car D) (core g T (A i))) := by
  rw [null_array]
  refine Finset.inf_congr rfl fun i _ => ?_
  erw [g.termsπ_proj, T.pre_seq, null_term]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
