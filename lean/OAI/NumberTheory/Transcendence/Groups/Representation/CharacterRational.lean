module

public import OAI.NumberTheory.Transcendence.Groups.Representation.Weight
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Rationality of characters

`Regular.rationalOn_character`: any regular character on a closed subgroup defined over
an algebraically closed field K is itself defined over K. We use a countability argument
compatible with the ℂ-points setup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Cardinal Set


lemma rank_coords_le_aleph0 (X : Type) [Preaffine X] [Affine X] :
    Module.rank ℂ (coords X) ≤ ℵ₀ := by
  obtain ⟨ι, _, f, h⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType ℂ (coords X))
  refine (f.toLinearMap.rank_le_of_surjective h).trans ?_
  rw [← (MvPolynomial.basisMonomials ι ℂ).mk_eq_rank'']
  rw [mk_congr Finsupp.equivFunOnFinite]
  exact mk_le_aleph0

lemma characters_countable (X : Type) [Group X] [Preaffine X] [Affine X] :
    Countable (characters X) := by
  let f (χ : characters X) : coords X :=
    ⟨charFn χ.val, (mem_characters.mp χ.prop).charFn.mem_coords⟩
  have li : LinearIndependent ℂ f :=
    .of_comp (coords X).val.toLinearMap
      (linearIndependent_charFn.comp Subtype.val Subtype.val_injective)
  exact mk_le_aleph0_iff.mp (li.cardinal_le_rank.trans (rank_coords_le_aleph0 X))

variable {X : Type} [Group X] [HasSigma X] [TwistMul X] {G H : Subgroup X}

/-- Conjugation (and restriction) of characters by a field automorphism. -/
def twistCharacter (χ : G →* ℂˣ) (σ : GalC)
    (h : MapsTo (twist σ.symm) (H : Set X) G) : H →* ℂˣ where
  toFun x := twist σ (χ ⟨_, h x.prop⟩)
  map_one' := by
    rw [show (⟨_, h (1 : H).prop⟩ : G) = 1 from Subtype.ext (twist_one _), map_one, twist_one]
  map_mul' x y := by
    rw [← twist_mul, ← map_mul]
    congr 2
    exact Subtype.ext (twist_mul ..)

lemma twistCharacter_apply (χ : G →* ℂˣ) {σ : GalC}
    (h : MapsTo (twist σ.symm) (H : Set X) G) {x : H} {y : G} (he : twist σ y.val = x.val) :
    twistCharacter χ σ h x = twist σ (χ y) := by
  show twist σ (χ ⟨_, h x.prop⟩) = _
  have : twist σ.symm x.val = y.val := by rw [← he, twist_symm_twist]
  rw [show (⟨_, h x.prop⟩ : G) = y from Subtype.ext this]

variable [Preaffine X] [RationalFrame X]

lemma Regular.twist_character {χ : G →* ℂˣ} (hχ : Regular χ)
    (σ : GalC) (h : MapsTo (twist σ.symm) (H : Set X) G) :
    Regular (twistCharacter χ σ h) :=
  hχ.conjugate_on σ h

variable [Affine X] {K : Type} [Field K] [Algebra K ℂ] [IsAlgClosed K]

lemma Regular.rationalPoint_character {χ : G →* ℂˣ} (hχ : Regular χ)
    (hG : ZClosed (G : Set X)) (hK : DefinedOver K (G : Set X))
    {x : G} (hx : IsRationalPoint K x.val) :
    IsRationalPoint K (χ x) := by
  have : Affine G := hG.affine
  have := characters_countable G
  rw [isRationalPoint_units_iff, isRationalPoint_iff]
  change (χ x : ℂ) ∈ (⊥ : IntermediateField K ℂ)
  rw [← (algebraicClosure K ℂ).eq_bot_of_isAlgClosed_of_isAlgebraic,
    mem_algebraicClosure_iff]
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  apply Fields.isAlgebraic_of_countable_orbit
  refine (countable_range (fun ψ : characters G => (ψ.val x : ℂ))).mono ?_
  rintro _ ⟨σ, rfl⟩
  have hσ : Fixes σ.toRingEquiv K := σ.commutes
  exact ⟨⟨_, mem_characters.mpr (hχ.twist_character _ (hK _ hσ.symm))⟩,
    congrArg Units.val (twistCharacter_apply χ (hK _ hσ.symm) (hx _ hσ))⟩

/-- Regular characters of an algebraic group defined over an algebraically closed field
are defined over that field. -/
lemma Regular.rationalOn_character {χ : G →* ℂˣ} (hχ : Regular χ)
    (hG : ZClosed (G : Set X)) (hK : DefinedOver K (G : Set X)) :
    RationalOn K χ := by
  intro σ hσ x hx hx'
  let h : MapsTo (twist σ.symm) (G : Set X) G := hK _ hσ.symm
  rw [← twistCharacter_apply χ h (x := ⟨_,hx'⟩) (y := ⟨x,hx⟩) rfl]
  let s := {x : X | x ∈ (G : Set X) ∧ IsRationalPoint K x}
  refine (hχ.twist_character _ h).eqOn_zClosure (s := Subtype.val ⁻¹' s) hχ ?_ ?_
  · intro y hy
    rw [twistCharacter_apply χ h (hy.2 _ hσ)]
    exact hχ.rationalPoint_character hG hK hy.2 _ hσ
  · rw [zClosure_subtype_preimage (fun _ hy => hy.1), hG.zClosure_isRationalPoint hK]
    exact hx'

end OAI.NumberTheory.Transcendence.Groups
