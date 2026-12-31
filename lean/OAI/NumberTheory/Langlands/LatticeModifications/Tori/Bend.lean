module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Reflex
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

open Langlands

open scoped Classical
variable {n : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [IsGalois ℚ E]

private def arc (s : F →ₐ[ℚ] E) (θ : Gal(E/ℚ)) := (θ⁻¹).toAlgHom.comp s

private lemma gal (s t : F →ₐ[ℚ] E) (y : E) :
    s (t.toRingHom.algebraNorm y) = ∏ θ : {θ // arc s θ = t}, θ.val y := by
  let := t.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ F E
  let u := AlgEquiv.ofBijective (s.liftNormal E) (AlgHom.normal_bijective ℚ E E _)
  have h (x) : u (algebraMap F E x) = s x := s.liftNormal_commutes E x
  change s (Algebra.norm F y) = _
  rw [← h,Algebra.norm_eq_prod_automorphisms,map_prod]
  let k := fun v : Gal(E/F) => u * v.restrictScalars ℚ
  have p (v) : arc s (k v) = t := by
    ext x
    change (k v).symm (s x) = _
    rw [AlgEquiv.symm_apply_eq]
    change s x = u (v (algebraMap F E x))
    rw [v.commutes,h]
  let j (θ : {θ // arc s θ = t}) : Gal(E/F) :=
    { u⁻¹ * θ.val with
      commutes' := by
        intro x
        change u.symm (θ.val (algebraMap F E x)) = _
        rw [AlgEquiv.symm_apply_eq,h]
        rw [← AlgEquiv.eq_symm_apply]
        exact (DFunLike.congr_fun θ.property x).symm }
  let e : Gal(E/F) ≃ {θ // arc s θ = t} :=
    { toFun v := ⟨_,p v⟩
      invFun := j
      left_inv v := AlgEquiv.ext (fun x => u.symm_apply_apply (v x))
      right_inv θ := Subtype.ext (AlgEquiv.ext fun x => u.apply_symm_apply (θ.val x)) }
  exact Fintype.prod_equiv e _ _ fun _ => rfl

/-- Multiplicative fibre identity. -/
public lemma bent
    (η : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) (s : F →ₐ[ℚ] E) (j)
    (prod : ∀ (t : F →ₐ[ℚ] E) (I : Type) [Fintype I] (u : I → E →+* E),
      (∀ y, s (t.toRingHom.algebraNorm y) = ∏ i, u i y) →
      Idele.map s.toRingHom (Idele.norm t.toRingHom x) = ∏ i, Idele.map (u i) x) :
    Idele.map s.toRingHom (reflex η x j) =
      ∏ θ : Gal(E/ℚ), Idele.map θ.toRingHom x ^ η ((θ⁻¹).toAlgHom.comp s) j := by
  conv_rhs => rw [← Fintype.prod_fiberwise (arc s)]
  rw [reflex_apply,map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_zpow,prod t {θ // arc s θ = t} (fun θ => θ.val.toRingHom) (gal s t),
    ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun θ _ =>
    congrArg (fun a => Idele.map θ.val.toRingHom x ^ η a j) θ.property.symm

omit [IsGalois ℚ E] in
public lemma bend_time (η : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) (j)
    (vol : ∀ t : F →+* E, Idele.modulus F (Idele.norm t x) = Idele.modulus E x) :
    Idele.time F (reflex η x j) = Idele.time E x ^ ∑ σ, η σ j := by
  rw [reflex_apply,map_prod]
  generalize (Finset.univ : Finset (F →ₐ[ℚ] E)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,zpow_add,ih,map_zpow]
    congr 2
    rw [Idele.time_apply,vol]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
