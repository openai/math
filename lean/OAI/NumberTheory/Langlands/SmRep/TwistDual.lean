module

public import OAI.NumberTheory.Langlands.SmRep.TwistBasic
public import OAI.NumberTheory.Langlands.SmRep.DualBasic
public import OAI.NumberTheory.Langlands.SmRep.Conjugate

/-!
# Duality with twists and conjugation
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

section

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

def twistDual (π : SmRep G) (χ : G →ₜ* ℂˣ) :
    (π.dual.twist χ⁻¹).Iso (π.twist χ).dual :=
  (Hom.ofPairing (π.dual.twist χ⁻¹) (π.twist χ) π.eval (by
    intro g l x
    rw [twist_ρ, twist_ρ]
    change π.eval ((((χ g)⁻¹ : ℂˣ) : ℂ) • π.dual.ρ g l) ((χ g : ℂ) • π.ρ g x) = _
    rw [map_smul, map_smul, LinearMap.smul_apply, π.eval_invariant,
      Units.val_inv_eq_inv_val, smul_inv_smul₀ (χ g).ne_zero])).ofBijective (by
      constructor
      · intro l l' he
        exact π.eval_injective (by exact congrArg (π.twist χ).eval he)
      · intro l
        refine ⟨π.mkDual ((π.twist χ).eval l) ?_, (π.twist χ).eval_injective (by rfl)⟩
        filter_upwards [(π.twist χ).eval_smooth l, eventually_eq_one_char χ] with g h hg x
        specialize h x
        rw [twist_ρ, hg, Units.val_one, one_smul] at h
        exact h)

lemma eval_twistDual (π : SmRep G) (χ : G →ₜ* ℂˣ) (l : π.dual) (x : π) :
    (π.twist χ).eval (π.twistDual χ l) x = π.eval l x := rfl

end

open scoped ComplexConjugate

variable [IsTopologicalGroup G] (π : SmRep G)

def conjugateDualHom : π.dual.conjugate.Hom π.conjugate.dual :=
  Hom.ofPairing _ _
    { toFun := fun l =>
        { toFun := fun x => conj (π.eval (π.dual.unbar l) (π.unbar x))
          map_add' := by intros; simp
          map_smul' := by intros; simp [map_smulₛₗ] }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [map_smulₛₗ] }
    (by intros; exact congrArg conj (π.eval_invariant ..))

lemma eval_conjugateDualHom (l x) :
    π.conjugate.eval (π.conjugateDualHom l) x = conj (π.eval (π.dual.unbar l) (π.unbar x)) :=
  rfl

def conjugateDual : π.dual.conjugate.Iso π.conjugate.dual :=
  π.conjugateDualHom.ofBijective (by
    constructor
    · intro l l' e
      refine π.dual.unbar.injective (π.dual_ext (fun x => ?_))
      rw [← unbar_bar π x]
      apply (starRingEnd ℂ).injective
      rw [← eval_conjugateDualHom, ← eval_conjugateDualHom, e]
    · intro l
      let d := π.conjugate.conjugateDualHom (π.conjugate.dual.bar l)
      refine ⟨π.dual.bar (π.conjugateConjugate.symm.dual d), π.conjugate.dual_ext (fun x => ?_)⟩
      rw [eval_conjugateDualHom, unbar_bar, Iso.eval_dual, eval_conjugateDualHom,
        unbar_bar, starRingEnd_self_apply]
      rfl)

lemma eval_conjugateDual (l x) :
    π.conjugate.eval (π.conjugateDual l) x = conj (π.eval (π.dual.unbar l) (π.unbar x)) :=
  rfl

end OAI.NumberTheory.Langlands.SmRep
