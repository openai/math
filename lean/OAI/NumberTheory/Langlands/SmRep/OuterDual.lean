module

public import OAI.NumberTheory.Langlands.SmRep.Contraction
public import OAI.NumberTheory.Langlands.SmRep.OuterAdmissible
public import OAI.NumberTheory.Langlands.SmRep.Dual

/-!
# Smooth dual of an external tensor product
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

variable [IsTopologicalGroup G] [IsTopologicalGroup H] (π : SmRep G) (σ : SmRep H)

def outerEval : π.dual.V ⊗[ℂ] σ.dual.V →ₗ[ℂ] π.V ⊗[ℂ] σ.V →ₗ[ℂ] ℂ :=
  (TensorProduct.dualDistrib ℂ π σ).comp (TensorProduct.map π.eval σ.eval)

lemma outerEval_tmul (l : π.dual) (m : σ.dual) (x : π) (y : σ) :
    π.outerEval σ (l ⊗ₜ[ℂ] m) (x ⊗ₜ[ℂ] y) = π.eval l x * σ.eval m y := by
  rw [outerEval, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply]

def outerDual : (π.dual.outer σ.dual).Hom (π.outer σ).dual :=
  Hom.ofPairing _ _ (π.outerEval σ) (by
    intro g t u
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul l m =>
      induction u using TensorProduct.inductionOn with
      | add a b ha hb => simp [ha,hb]
      | tmul x y =>
        rw [outer_ρ_tmul,outer_ρ_tmul,outerEval_tmul,outerEval_tmul,
          eval_invariant,eval_invariant])

@[simp] lemma eval_outerDual_tmul (l : π.dual) (m : σ.dual) (x : π) (y : σ) :
    (π.outer σ).eval (π.outerDual σ (l ⊗ₜ[ℂ] m)) (x ⊗ₜ[ℂ] y) =
      π.eval l x * σ.eval m y :=
  π.outerEval_tmul ..

lemma outerDual_injective : Function.Injective (π.outerDual σ) := by
  have eq (x : π) (y : σ) (t : π.dual.V ⊗[ℂ] σ.dual.V) :
      σ.eval.flip y (contractLeft σ.dual (π.eval.flip x) t) =
        (π.outer σ).eval (π.outerDual σ t) (x ⊗ₜ[ℂ] y) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]; rfl
    | tmul l m => rw [contractLeft_tmul,map_smul,eval_outerDual_tmul]; rfl
  intro t u h
  exact tensor_ext_of_pairings π.eval.flip σ.eval.flip
    (fun _ _ => π.dual_ext) (fun _ _ => σ.dual_ext) (fun _ _ => by rw [eq,eq,h])

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

lemma outerDual_flip_injective : Function.Injective (π.outerDual σ).flip := by
  have eq (l : π.dual) (m : σ.dual) (t : π.V ⊗[ℂ] σ.V) :
      σ.eval m (contractLeft σ (π.eval l) t) =
        (π.dual.outer σ.dual).eval ((π.outerDual σ).flip t) (l ⊗ₜ[ℂ] m) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]; rfl
    | tmul x y => rw [contractLeft_tmul,map_smul,Hom.eval_flip,eval_outerDual_tmul]; rfl
  intro t u h
  exact tensor_ext_of_pairings π.eval σ.eval
    (fun _ _ => π.ext_dual) (fun _ _ => σ.ext_dual) (fun _ _ => by rw [eq,eq,h])

def outerDualIso (hp : π.Admissible) (hs : σ.Admissible) :
    (π.dual.outer σ.dual).Iso (π.outer σ).dual :=
  (π.outerDual σ).ofBijective
    (Hom.bijective_of_injective_flip (π.outerDual σ) (hp.outer hs)
      (π.outerDual_injective σ) (π.outerDual_flip_injective σ))

lemma outerDualIso_apply (hp hs) (t : π.dual.outer σ.dual) :
    π.outerDualIso σ hp hs t = π.outerDual σ t := rfl

end OAI.NumberTheory.Langlands.SmRep
