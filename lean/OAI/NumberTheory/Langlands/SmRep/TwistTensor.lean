module

public import OAI.NumberTheory.Langlands.SmRep.TwistBasic
public import OAI.NumberTheory.Langlands.SmRep.Conjugate

/-!
# Tensor products, twists and conjugation
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct ComplexConjugate

variable (π σ : SmRep G) (τ : SmRep H)

def conjugateTensor : (π.conjugate.tensor σ.conjugate).Iso (π.tensor σ).conjugate :=
  ⟨(TensorProduct.congr π.unbar σ.unbar).trans (π.tensor σ).bar, by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [tensor_ρ_tmul, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, TensorProduct.congr_tmul, ← bar_ρ, tensor_ρ_tmul]
      rfl
    | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]⟩

lemma conjugateTensor_tmul (x : π.conjugate) (y : σ.conjugate) :
    conjugateTensor π σ (x ⊗ₜ[ℂ] y) = (π.tensor σ).bar (π.unbar x ⊗ₜ[ℂ] σ.unbar y) :=
  congrArg _ (TensorProduct.congr_tmul ..)

def conjugateOuter : (π.conjugate.outer τ.conjugate).Iso (π.outer τ).conjugate :=
  conjugateTensor (π.pull (.fst G H)) (τ.pull (.snd G H))

lemma conjugateOuter_tmul (x : π.conjugate) (y : τ.conjugate) :
    conjugateOuter π τ (x ⊗ₜ[ℂ] y) = (π.outer τ).bar (π.unbar x ⊗ₜ[ℂ] τ.unbar y) :=
  conjugateTensor_tmul (π.pull _) (τ.pull _) x y

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable (χ χ' : G →ₜ* ℂˣ)

lemma conjugate_twist (h : ∀ g, (χ' g : ℂ) = conj (χ g : ℂ)) :
    (π.twist χ).conjugate = π.conjugate.twist χ' := by
  apply mk_ext
  intro g x
  apply π.unbar.injective
  change (χ g : ℂ) • π.ρ g (π.unbar x) = conj (χ' g : ℂ) • π.ρ g (π.unbar x)
  rw [h, starRingEnd_self_apply]

lemma tensor_twist :
    (π.twist χ).tensor (σ.twist χ') = (π.tensor σ).twist (χ * χ') := by
  apply mk_ext
  intro g x
  change ((π.twist χ).tensor (σ.twist χ')).ρ g x = ((π.tensor σ).twist _).ρ g x
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [tensor_ρ_tmul, twist_ρ, twist_ρ, twist_ρ, tensor_ρ_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rfl
  | add _ _ h k => rw [map_add, map_add, h, k]

lemma twist_tensor_left : (π.tensor σ).twist χ = (π.twist χ).tensor σ := by
  have e := tensor_twist π σ χ 1
  rw [twist_one,show χ * 1 = χ from mul_one χ] at e
  exact e.symm

lemma twist_tensor_right : (π.tensor σ).twist χ = π.tensor (σ.twist χ) := by
  have e := tensor_twist π σ 1 χ
  rw [twist_one,show 1 * χ = χ from one_mul χ] at e
  exact e.symm

def charTensor : ((char χ).tensor π).Iso (π.twist χ) :=
  ⟨TensorProduct.lid ℂ π,by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [tensor_ρ_tmul, char_ρ, twist_ρ]
      erw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul, smul_smul]
    | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]⟩

lemma charTensor_tmul (z : ℂ) (x : π) : charTensor π χ (z ⊗ₜ[ℂ] x) = z • x :=
  TensorProduct.lid_tmul ..

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

lemma outer_twist (ν : H →ₜ* ℂˣ) :
    (π.twist χ).outer (τ.twist ν) =
      (π.outer τ).twist (χ.comp (.fst G H) * ν.comp (.snd G H)) :=
  tensor_twist (π.pull _) (τ.pull _) (χ.comp (.fst G H)) (ν.comp (.snd G H))

lemma twist_outer (ν : G × H →ₜ* ℂˣ) :
    (π.outer τ).twist ν =
      (π.twist (ν.comp (.inl G H))).outer (τ.twist (ν.comp (.inr G H))) := by
  rw [outer_twist]
  congr 1
  ext ⟨g,h⟩
  change (ν (g,h) : ℂ) = ((ν (g,1) * ν (1,h) : ℂˣ) : ℂ)
  rw [← map_mul]
  simp

end OAI.NumberTheory.Langlands.SmRep
