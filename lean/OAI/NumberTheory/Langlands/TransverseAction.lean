module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.ActionA.Orbit
public import OAI.NumberTheory.Langlands.ActionA.Measured
import OAI.NumberTheory.Langlands.ActionA.ModFun.CylinderPP
import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Action formulation of the projection estimates

The module object M giving the overlap is arbitrary. Apply Projects directly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {A H : Ac.{0}} [Tensor A] [Abel H]

/-- Overlap in the shared factor M. -/
def ActionA.overlap (S : ActionA H A) {M : H} {B X : A}
    (U : Sb (S M B)) (D : Sb (S M X)) : Sb (S (S M B) X) :=
  (S.right X).sub U ⊓ (S.swap M X B).hom.push ((S.right B).sub D)

variable [Measured H] [Abel A] [Measured A]

/-- Balance at threshold y, defect η. -/
def ActionA.Balanced (S : ActionA H A) {M : H} {X : A} (D : Sb (S M X)) (y η : ℝ) : Prop :=
  ∀ (B : A) (U : Sb (S M B)),
    (len H).sb (S.overlap U D) ≤ (len H).sb U * y + η * len A B

namespace Transverse

variable {S : ActionA H A} {M : H} {X W Z : A}
variable {y η ε : ℝ} {f : Mor (X ⊗ₒ W) Z}


theorem Projects.action (hf : Projects (len A) f y ε)
    (hc : S.Coherent) (hm : S.IsMeasured)
    {D : Sb (S M X)} (hb : S.Balanced D y η) :
    (len H).sb ((S.right W).sub D ⊓
        ((S.assoc M X W).hom ≫ₐ S.map (aid M) f).ker) ≤
      (η + len H M * ε) * len A W := by
  let F := S.orbitLeft hc M
  let L := F.toAF.ppLength (len H)
  let T := F.tensorPP hm.right_exact
  have he : Eval (len A) T L := by
    refine ⟨F.toAF.ppLength_mono _, ?_⟩
    intro B Y V
    change Sb (S M Y) at V
    change (len H).sb ((S.assoc M Y B).hom.push ((S.right B).sub V)) =
      (len H).sb V * len A B
    rw [Length.sb_push_monic _ (S.assoc _ _ _).hom_monic, (hm.right_scales _).sb_mul, mul_comm]
  have hb' : Balanced (len A) T L (X := X) D y η := by
    intro B U
    change Sb (S M B) at U
    change (len H).sb (
      (S.assoc M B X).hom.push ((S.right X).sub U) ⊓
      (S.map (aid M) (tBraid X B).hom).push
        ((S.assoc M X B).hom.push ((S.right B).sub D))) ≤ _
    rw [← Mor.seq_push, ← S.swap_assoc, Mor.seq_push,
      ← (S.assoc _ _ _).hom_monic.push_inf, Length.sb_push_monic _ (S.assoc _ _ _).hom_monic]
    exact hb B U

  have hs : scale L = len H M :=
    ((len H).sb_top _).trans ((len H).iso (S.unit M))
  rw [← hs, ← Mor.pull_bot, Mor.seq_pull,
    ← Length.sb_push_monic _ (S.assoc M X W).hom_monic, Mor.push_inf_pull]
  exact hf he hb'

end Transverse
end OAI.NumberTheory.Langlands
