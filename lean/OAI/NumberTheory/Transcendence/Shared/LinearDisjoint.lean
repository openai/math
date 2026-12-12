module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Linear disjointness over a common part

`IntermediateField.LinearDisjointOver L A B` bundles `L ≤ A`, `L ≤ B` and standard
linear disjointness of A and B over L. API e.g. `.linearIndependent_left` and
`.algebraicIndependent_left` (families valued in ambient field).

Also `Subalgebra.LinearDisjointOver` for commutative rings.

Both versions hold for the adjunction of an algebraically independent family on one side.
-/

@[expose] public section
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]


namespace OAI.NumberTheory.Transcendence

open MvPolynomial

lemma algebraicIndependent_iff_monomials {ι : Type*} {x : ι → S} :
    AlgebraicIndependent R x ↔
      LinearIndependent R (fun d : ι →₀ ℕ => d.prod fun i k => x i ^ k) := by
  let f := (aeval (R := R) x).toLinearMap
  have he : (fun d : ι →₀ ℕ => d.prod fun i k => x i ^ k) =
      f ∘ basisMonomials ι R := by
    ext
    simp [f, coe_basisMonomials, aeval_monomial]
  rw [he]
  exact ⟨fun h => (basisMonomials ι R).linearIndependent.map_injOn f h.injOn,
    fun h => LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq h⟩

end OAI.NumberTheory.Transcendence

namespace Subalgebra

variable {L A B : Subalgebra R S}

/-- View `A` as an algebra over its subalgebra `L`. -/
def extendScalars (h : L ≤ A) : Subalgebra L S :=
  { A with
    algebraMap_mem' := fun x => h x.2 }

/-- Linear disjointness over L. In particular induces an isomorphism A ⊗[L] B ≃ A ⊔ B
by multiplication via `.disjoint.mulMap` (see also `extendScalars_sup`). -/
structure LinearDisjointOver (L A B : Subalgebra R S) : Prop where
  le_left : L ≤ A
  le_right : L ≤ B
  disjoint : (extendScalars le_left).LinearDisjoint (extendScalars le_right)

lemma LinearDisjointOver.symm (h : LinearDisjointOver L A B) : LinearDisjointOver L B A :=
  ⟨_, _, h.disjoint.symm⟩

lemma extendScalars_adjoin (L : Subalgebra R S) (s : Set S) :
    extendScalars (show L ≤ L ⊔ Algebra.adjoin R s from le_sup_left) =
      Algebra.adjoin L s := by
  apply le_antisymm
  · change L ⊔ _ ≤ (Algebra.adjoin L s).restrictScalars R
    exact sup_le (fun z hz => (Algebra.adjoin L s).algebraMap_mem ⟨z,hz⟩)
      (Algebra.adjoin_le Algebra.subset_adjoin)
  · exact Algebra.adjoin_le ((show s ⊆ Algebra.adjoin R s from Algebra.subset_adjoin).trans
      (show Algebra.adjoin R s ≤ _ from le_sup_right))

variable {ι : Type*} {x : ι → S}

open MvPolynomial

lemma LinearDisjoint.of_polynomial (hinj : Function.Injective (algebraMap R A))
    (hx : AlgebraicIndependent A x) : A.LinearDisjoint (Algebra.adjoin R (Set.range x)) := by
  have h : AlgebraicIndependent R x := hx.restrictScalars hinj
  apply LinearDisjoint.of_basis_right _ _
    ((basisMonomials ι R).map h.aevalEquiv.toLinearEquiv)
  convert! OAI.NumberTheory.Transcendence.algebraicIndependent_iff_monomials.mp hx using 1
  ext
  simp [coe_basisMonomials, aeval_monomial]

lemma LinearDisjointOver.of_polynomial (h : L ≤ A) (hx : AlgebraicIndependent A x) :
    LinearDisjointOver L A (L ⊔ Algebra.adjoin R (Set.range x)) := by
  refine ⟨h, le_sup_left, ?_⟩
  rw [extendScalars_adjoin]
  exact LinearDisjoint.of_polynomial (fun _ _ he => Subtype.ext (congr_arg (extendScalars h).val he)) hx

lemma mem_range_of_polynomial (hx : AlgebraicIndependent A x)
    {z : S} (ha : z ∈ A) (hz : z ∈ Algebra.adjoin R (Set.range x)) :
    z ∈ Set.range (algebraMap R S) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hz
  obtain ⟨p, hp⟩ := hz
  have he : MvPolynomial.map (algebraMap R A) p = C ⟨z,ha⟩ :=
    hx (by rw [aeval_map_algebraMap, aeval_C]; exact hp)
  have ht := congr_arg constantCoeff he
  rw [constantCoeff_map, constantCoeff_C] at ht
  exact ⟨_, congr_arg A.val ht⟩

lemma inf_eq_of_polynomial (h : L ≤ A) (hx : AlgebraicIndependent A x) :
    A ⊓ (L ⊔ Algebra.adjoin R (Set.range x)) = L := by
  refine le_antisymm ?_ (le_inf h le_sup_left)
  rintro z ⟨ha,hz⟩
  obtain ⟨w,rfl⟩ := mem_range_of_polynomial (A := extendScalars h) hx ha
    (by rw [← extendScalars_adjoin]; exact hz)
  exact w.property

end Subalgebra

namespace IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {L A B A' B' : IntermediateField K E} {ι : Type*} {x : ι → E}

structure LinearDisjointOver (L A B : IntermediateField K E) : Prop where
  le_left : L ≤ A
  le_right : L ≤ B
  disjoint : (extendScalars le_left).LinearDisjoint (extendScalars le_right)

open scoped algebraAdjoinAdjoin in
lemma LinearDisjoint.of_algebra_adjoin {s : Set E}
    (h : A.toSubalgebra.LinearDisjoint (Algebra.adjoin K s)) :
    A.LinearDisjoint (adjoin K s) := by
  let b := Module.Free.chooseBasis K A
  exact .of_basis_left b ((LinearIndependent.iff_fractionRing _ _).mp
    (h.linearIndependent_left_of_flat b.linearIndependent))

lemma LinearDisjoint.of_polynomial (hx : AlgebraicIndependent A x) :
    A.LinearDisjoint (adjoin K (Set.range x)) :=
  .of_algebra_adjoin (.of_polynomial (algebraMap K A).injective hx)

namespace LinearDisjointOver

variable (h : LinearDisjointOver L A B)

lemma symm (h : LinearDisjointOver L A B) : LinearDisjointOver L B A :=
  ⟨_, _, h.disjoint.symm⟩

include h

lemma mono (h₁ : L ≤ A') (h₂ : L ≤ B') (h₃ : A' ≤ A) (h₄ : B' ≤ B) :
    LinearDisjointOver L A' B' :=
  ⟨h₁, h₂, h.disjoint.of_le h₃ h₄⟩

lemma mono_left (h₁ : L ≤ A') (h₂ : A' ≤ A) : LinearDisjointOver L A' B :=
  h.mono h₁ h.le_right h₂ le_rfl

lemma mono_right (h₁ : L ≤ B') (h₂ : B' ≤ B) : LinearDisjointOver L A B' :=
  h.mono h.le_left h₁ le_rfl h₂

lemma inf_eq : A ⊓ B = L := by
  have he := h.disjoint.inf_eq_bot
  rw [extendScalars_inf] at he
  have he' := congr_arg (restrictScalars K) he
  rwa [extendScalars_restrictScalars, restrictScalars_bot_eq_self] at he'

lemma linearIndependent_left (hx : LinearIndependent L x) (ha : ∀ i, x i ∈ A) :
    LinearIndependent B x :=
  let y : ι → extendScalars h.le_left := fun i => ⟨x i, ha i⟩
  have hy : LinearIndependent L y :=
    LinearIndependent.of_comp (extendScalars h.le_left).val.toLinearMap hx
  (h.disjoint.symm.linearIndependent_right (b := y) hy)

lemma algebraicIndependent_left (hx : AlgebraicIndependent L x) (ha : ∀ i, x i ∈ A) :
    AlgebraicIndependent B x := by
  rw [OAI.NumberTheory.Transcendence.algebraicIndependent_iff_monomials] at hx ⊢
  exact h.linearIndependent_left hx (fun _ => _root_.prod_mem fun i _ => _root_.pow_mem (ha i) _)

omit h

lemma of_polynomial (ha : L ≤ A) (hx : AlgebraicIndependent A x) :
    LinearDisjointOver L A (L ⊔ adjoin K (Set.range x)) := by
  have he : extendScalars (show L ≤ L ⊔ adjoin K (Set.range x) from le_sup_left) =
      adjoin L (Set.range x) :=
    restrictScalars_injective K (by rw [extendScalars_restrictScalars,
      restrictScalars_adjoin_eq_sup])
  refine ⟨ha, le_sup_left, ?_⟩
  rw [he]
  exact LinearDisjoint.of_polynomial hx

end LinearDisjointOver
end IntermediateField

namespace Subalgebra

open scoped TensorProduct

variable {L A B : Subalgebra R S} {T : Type*} [CommRing T]

lemma extendScalars_sup (h : L ≤ A) (k : L ≤ B) :
    extendScalars h ⊔ extendScalars k =
      extendScalars (show L ≤ A ⊔ B from h.trans le_sup_left) := by
  apply le_antisymm
  · exact sup_le (show A ≤ A ⊔ B from le_sup_left) (show B ≤ A ⊔ B from le_sup_right)
  · change A ⊔ B ≤ (extendScalars h ⊔ extendScalars k).restrictScalars R
    exact sup_le (show extendScalars h ≤ _ ⊔ _ from le_sup_left)
      (show extendScalars k ≤ _ ⊔ _ from le_sup_right)

lemma LinearDisjoint.amalgamate (h : A.LinearDisjoint B) (f : A →+* T) (g : B →+* T)
    (he : ∀ r, f (algebraMap R A r) = g (algebraMap R B r)) :
    ∃ u : ↥(A ⊔ B) →+* T,
      (∀ x : A, u (inclusion le_sup_left x) = f x) ∧
      ∀ y : B, u (inclusion le_sup_right y) = g y := by
  let := (f.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] T := { f with commutes' := fun _ => rfl }
  let g' : B →ₐ[R] T := { g with commutes' := fun r => (he r).symm }
  let v : A ⊗[R] B →ₐ[R] T := Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all ..)
  let u := v.comp h.mulMap.symm.toAlgHom
  have hu (x : A) (y : B) : u (h.mulMap (x ⊗ₜ y)) = f x * g y := by
    change v (h.mulMap.symm _) = _
    rw [AlgEquiv.symm_apply_apply]
    unfold v
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  refine ⟨u.toRingHom, fun x => ?_, fun y => ?_⟩
  · change u _ = _
    rw [show inclusion (show A ≤ A ⊔ B from le_sup_left) x = h.mulMap (x ⊗ₜ 1) from
        Subtype.ext (mul_one _).symm, hu, map_one, mul_one]
  · change u _ = _
    rw [show inclusion (show B ≤ A ⊔ B from le_sup_right) y = h.mulMap (1 ⊗ₜ y) from
        Subtype.ext (one_mul _).symm, hu, map_one, one_mul]

lemma LinearDisjointOver.amalgamate [Algebra R T]
    (h : LinearDisjointOver L A B) (f : A →ₐ[R] T) (g : B →ₐ[R] T)
    (he : ∀ z : L, f (inclusion h.le_left z) = g (inclusion h.le_right z)) :
    ∃ u : ↥(A ⊔ B) →ₐ[R] T,
      (∀ x : A, u (inclusion le_sup_left x) = f x) ∧
      ∀ y : B, u (inclusion le_sup_right y) = g y := by
  obtain ⟨v,ha,hb⟩ := h.disjoint.amalgamate f.toRingHom g.toRingHom he
  let u : ↥(A ⊔ B) →+* T :=
    v.comp (inclusion (extendScalars_sup h.le_left h.le_right).ge).toRingHom
  have left (x : A) : u (inclusion le_sup_left x) = f x := ha x
  refine ⟨{u with commutes' := fun r => ?_}, left, hb⟩
  exact (left (algebraMap R A r)).trans (f.commutes r)

end Subalgebra
