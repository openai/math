module

public import OAI.NumberTheory.Transcendence.Schanuel.Counterexample
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! # A residue calculation for exponential discrepancies

The residue of a logarithmic differential is the order, while an exact
differential has residue zero. In consequence, if one multiplicative
coordinate of a discrepancy system is nonconstant, we can detect an
integral vector (nonzero on that coordinate) through the discrepancies
modulo constants-linear tests.

We implement this using Puiseux and Laurent series. The ambient field
need *not* be finitely generated.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open LaurentSeries

variable {k : Type} [Field k]

section Euler

open HahnSeries

private lemma coeff_dlog (s : k⸨X⸩) : (euler s / s).coeff 0 = (s.order : k) := by
  by_cases hs : s = 0
  · simp [hs]
  have eq : s.order + (s⁻¹).order = 0 := by
    rw [← order_mul hs (inv_ne_zero hs), mul_inv_cancel₀ hs, order_one]
  have a := hasOrder_order s
  have b := hasOrder_order (s⁻¹)
  rw [div_eq_mul_inv, ← eq, a.euler.coeff_mul_add b, coeff_euler,
      mul_assoc, ← a.coeff_mul_add b, mul_inv_cancel₀ hs, eq]
  simp

private def eulerDer : Derivation k k⸨X⸩ k⸨X⸩ :=
  Derivation.mk' euler (by
    intro a b
    rw [smul_eq_mul, smul_eq_mul, euler_mul, mul_comm (euler a), add_comm])

private lemma transc [CharZero k] : Transcendental k (single (1 : ℤ) (1 : k)) := by
  intro h
  have res := coeff_dlog (single (1 : ℤ) (1 : k))
  rw [show euler _ = 0 from FieldDerivation.deriv_zero_of_isAlgebraic eulerDer h,
    order_single one_ne_zero] at res
  simp at res

end Euler

variable {F E L : Type} [Field F] [Field E] [Field L]

private lemma extend [Algebra F E] [Algebra.IsAlgebraic F E] [IsAlgClosed L]
    (φ : F →+* L) :
    ∃ g : E →+* L, ∀ a, g (algebraMap F E a) = φ a :=
  letI := φ.toAlgebra
  let g : E →ₐ[F] L := IsAlgClosed.lift
  ⟨g.toRingHom, g.commutes⟩

section Expand

open HahnSeries

variable [CharZero k] [IsAlgClosed k]
  [Algebra k⸨X⸩ E] [Algebra.IsAlgebraic k⸨X⸩ E] [IsAlgClosed E]

private lemma expand_in (s : Set E) (hs : s.Finite) :
    ∃ (g : E →+* E) (e : ℕ+),
      (∀ x, g (algebraMap k⸨X⸩ E x) = algebraMap k⸨X⸩ E (expand e x)) ∧
      ∀ a ∈ s, ∃ x, algebraMap k⸨X⸩ E x = g a := by
  let L := IntermediateField.adjoin k⸨X⸩ s
  have := hs.to_subtype
  have : FiniteDimensional k⸨X⸩ L :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨e, φ, hφ⟩ := MumfordTate.Puiseux.exists_expand_lift k L
  obtain ⟨g, hg⟩ := extend (E := E) ((algebraMap k⸨X⸩ E).comp φ)
  refine ⟨g, e, fun x => ?_, fun a ha => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k⸨X⸩ L E x, hg, RingHom.comp_apply]
    exact congrArg _ (DFunLike.congr_fun hφ x)
  · exact ⟨_, (hg ⟨a, IntermediateField.subset_adjoin _ _ ha⟩).symm⟩

/-- Moving along a Laurent arc through the generic point. First, by
homogeneity, embed into an algebraic closure of the Laurent series field,
sending the distinguished variable to the series variable. Then, by
Puiseux, after expansion the finite test set lands in honest Laurent
series. -/
private lemma move [Algebra L F] (u : F →+* k)
    {x : F} (hx : Transcendental L x) (s : Set F) (hs : s.Finite) :
    ∃ (f : F →+* E) (e : ℕ+),
      (∀ a : L, f (algebraMap L F a) =
        algebraMap k⸨X⸩ E (C (u (algebraMap L F a)))) ∧
      f x = algebraMap k⸨X⸩ E (single (e : ℤ) 1) ∧
      ∀ a ∈ s, ∃ t, algebraMap k⸨X⸩ E t = f a := by
  let := (u.comp (algebraMap L F)).toAlgebra
  let j := algebraMap k⸨X⸩ E
  let := (j.comp (algebraMap L k⸨X⸩)).toAlgebra
  have : IsScalarTower L k⸨X⸩ E := .of_algebraMap_eq fun _ => rfl
  let ι : F →ₐ[L] E := { j.comp (C.comp u) with commutes' := fun _ => rfl }
  have h1 : Transcendental L (ι x) :=
    fun h => hx ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  have h2 : Transcendental L (j (single 1 1)) :=
    fun h => (transc.restrictScalars (algebraMap L k).injective)
      ((isAlgebraic_algebraMap_iff j.injective).mp h)
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_transcendental h1 h2
  let h := σ.toAlgHom.comp ι
  obtain ⟨g, e, hg, hgs⟩ := expand_in (k := k) (h '' s) (hs.image h)
  refine ⟨g.comp h.toRingHom, e, fun a => ?_, ?_, fun a ha => hgs _ ⟨a, ha, rfl⟩⟩
  · change g (h _) = _
    rw [h.commutes]
    exact (hg (C (u (algebraMap L F a)))).trans (congrArg _ (expand_C _ _))
  · change g (σ (ι x)) = _
    rw [hσ, show j = algebraMap _ _ from rfl, hg, expand_single, mul_one]

end Expand

section Projection

variable {ι : Type} [CharZero F] [CharZero E]

section

variable [Algebra F E]

/-- Pulling a derivation and its discrepancies through an arbitrary
linear projection. -/
public lemma project (y z : ι → F) (D : Derivation ℚ E E) (p : E →ₗ[F] F) :
    ∃ D' : Derivation ℚ F F,
      (∀ a, D' a = p (D (algebraMap F E a))) ∧
      ∀ i, p (disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D i) = disc y z D' i := by
  let d := p.restrictScalars ℚ ∘ₗ D.toLinearMap ∘ₗ (Algebra.linearMap F E).restrictScalars ℚ
  let D' := Derivation.mk' d (by
    intro a b
    change p (D (algebraMap F E _)) = _
    rw [map_mul, Derivation.leibniz, map_add, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, map_smul, map_smul]
    rfl)
  refine ⟨D', fun _ => rfl, fun i => ?_⟩
  rw [disc_apply, Function.comp_apply, Function.comp_apply, map_sub, div_eq_inv_mul,
    ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, ← div_eq_inv_mul]
  rfl
end

private lemma project_dot [Fintype ι] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (D : Derivation ℚ E E)
    (h : ∀ d : Derivation ℚ F F, (∀ x ∈ L, d x = 0) → c ⬝ᵥ disc y z d = 0)
    (hD : ∀ x ∈ L, D (f x) = 0) :
    (f ∘ c) ⬝ᵥ disc (f ∘ y) (f ∘ z) D = 0 := by
  let := f.toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro p
  obtain ⟨d, hd, hd'⟩ := project y z D p
  change p (((algebraMap F E) ∘ c) ⬝ᵥ
    disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D) = 0
  simp_rw [dotProduct, map_sum, Function.comp_apply, ← Algebra.smul_def, map_smul, hd']
  apply h d
  intro x hx
  rw [hd, show D (algebraMap F E x) = 0 from hD x hx, map_zero]
end Projection

variable [CharZero F] [CharZero E]

public lemma prolong (d : Derivation ℚ F F) (f : F →+* E) :
    ∃ D : Derivation ℚ E E, ∀ x, D (f x) = f (d x) := by
  let := f.toAlgebra
  obtain ⟨D, h, -⟩ := FieldDerivation.extend_derivation (E := E) algebraicIndependent_empty d 0
  exact ⟨D, h⟩

variable {ι : Type} [Fintype ι]

open HahnSeries

section Residue
variable [CharZero k]

private lemma laurent_relation [Algebra k⸨X⸩ E] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (u : F →+* k)
    (hf : ∀ a ∈ L, f a = algebraMap k⸨X⸩ E (C (u a)))
    (Y Z : ι → k⸨X⸩)
    (hY : ∀ i, algebraMap k⸨X⸩ E (Y i) = f (y i))
    (hZ : ∀ i, algebraMap k⸨X⸩ E (Z i) = f (z i))
    (hc : ∀ i, c i ∈ L)
    (hw : ∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) :
    c ⬝ᵥ (fun i => ((Y i).order : F)) = 0 := by
  obtain ⟨D, hD⟩ := prolong (eulerDer.restrictScalars ℚ) (algebraMap k⸨X⸩ E)
  change ∀ t, D _ = algebraMap _ _ (euler t) at hD
  have h : ∑ i, C (u (c i)) * (euler (Z i) - euler (Y i) / Y i) = 0 := by
    apply (algebraMap k⸨X⸩ E).injective
    have hc' i := (hf _ (hc i)).symm
    simp_rw [map_zero, map_sum, map_mul, hc', map_sub, map_div₀, ← hD, hY, hZ]
    exact project_dot L y z c f D hw fun a ha => by rw [hf a ha, hD, euler_C, map_zero]
  have r := congrArg (fun t => t.coeff 0) h
  apply u.injective
  simpa [coeff_sum, coeff_dlog, dotProduct] using r

/-- Residue principle: annihilating the discrepancy image over constants
forces annihilating an integral order vector. We prescribe a nonzero
order at one transcendental coordinate. -/
public theorem residue
    (L : IntermediateField ℚ F)
    (y z : ι → F) (i : ι) (hi : Transcendental L (y i)) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      ∀ c : ι → F, (∀ j, c j ∈ L) →
      (∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) →
      c ⬝ᵥ (fun j => (m j : F)) = 0 := by
  let k := AlgebraicClosure F
  let u := algebraMap F k
  let E := AlgebraicClosure k⸨X⸩
  obtain ⟨f, e, hf, hi, hm⟩ := move (E := E) u hi _
    ((Set.finite_range y).union (Set.finite_range z))
  choose Y hY using fun j => hm (y j) (.inl ⟨j, rfl⟩)
  choose Z hZ using fun j => hm (z j) (.inr ⟨j, rfl⟩)
  have hyi := (algebraMap k⸨X⸩ E).injective ((hY i).trans hi)
  refine ⟨fun j => (Y j).order, ?_, fun j hj => ?_, fun c =>
    laurent_relation L y z c f u (fun a ha => hf ⟨a, ha⟩) Y Z hY hZ⟩
  all_goals dsimp only
  · rw [hyi, order_single one_ne_zero]
    positivity
  · have h : Y j = 1 := (algebraMap k⸨X⸩ E).injective (by rw [hY, hj, map_one, map_one])
    rw [h, order_one]

end Residue

end OAI.NumberTheory.Transcendence.Schanuel.Ax
