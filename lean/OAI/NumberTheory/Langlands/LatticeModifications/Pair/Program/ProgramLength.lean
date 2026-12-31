module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ProgramBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Length of a double quotient
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Abel S] {X Y b : S}
variable {R : Type*} [AddCommMonoid R] [PartialOrder R]

lemma quot_pull_epic (ℓ : Length S R) {f : Mor X Y} (hf : f.Epic) (U : Sb Y) :
    ℓ (f.pull U).quot = ℓ U.quot := by
  rw [← ℓ.rk_epic (hf.seq U.proj_epic), ℓ.rk_eq_quot_ker, Mor.ker_seq, Sb.ker_proj]

variable [Tensor S] [TensorExact S]
variable (p : Program X) (q : Program Y)

lemma read_swap (ℓ : Length S R) (U : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    p.read q ℓ U = q.read p ℓ ((cross Y X b).hom.pull U) := by
  rw [read, read, ← interchange, quot_pull_epic _ (cross _ _ _).hom_epic]

variable [IsOrderedAddMonoid R] {σ : Scale S R}

lemma after_le (hb : σ.bat p.bat) (U : Sb (X ⊗ₒ b)) :
    σ.ℓ (p.after U).quot ≤ σ.ℓ U.quot := by
  rw [after]
  refine (σ.ℓ.quot_anti le_sup_left).trans_eq ?_
  rw [quot_pull_epic _ (tAssoc _ _ _).hom_epic,
    σ.ℓ.isIso ((tLeft_exact _).rightExact.quotComp_isIso U)]
  exact σ.len _ hb

lemma second_le (hb : σ.bat p.bat) (U : Sb (Y ⊗ₒ X ⊗ₒ b)) :
    σ.ℓ (p.second U).quot ≤ σ.ℓ U.quot := by
  have h := p.after_le hb ((cross X Y b).hom.pull U)
  rwa [← second_cross, quot_pull_epic _ (cross _ _ _).hom_epic,
    quot_pull_epic _ (cross _ _ _).hom_epic] at h

lemma read_le (hp : σ.bat p.bat) (hq : σ.bat q.bat) (U : Sb (X ⊗ₒ Y ⊗ₒ b)) :
    p.read q σ.ℓ U ≤ σ.ℓ U.quot :=
  (p.after_le hp _).trans (q.second_le hq _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
