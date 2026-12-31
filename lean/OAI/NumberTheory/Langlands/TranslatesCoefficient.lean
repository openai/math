module

public import OAI.NumberTheory.Langlands.TranslatesDefs

/-!
# Translating a coefficient

A scalar coefficient of a finite-dimensional representation has a finite-dimensional
translation representation. This latter representation is a subquotient and equals the given
representation if the vector is cyclic and the covector is separating. More generally for any
linear form on representation matrices we obtain a subquotient of `dim` copies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {k G : Type} [Field k] [Group G] (X : FRep k G) (v : X) (L : Module.Dual k X)
  {f : G → k}

namespace FRep

/-- Coefficient functions with fixed covector. -/
def observation : X →ₗ[k] (G → k) :=
  LinearMap.pi (fun g => L ∘ₗ X.ρ g)

theorem observation_ρ (g : G) (x : X) :
    X.observation L (X.ρ g x) = rightTranslate g (X.observation L x) := by
  funext h
  change L (X.ρ h (X.ρ g x)) = L (X.ρ (h * g) x)
  rw [map_mul, Module.End.mul_apply]

theorem observation_ρ_of_eq (hf : ∀ g, L (X.ρ g v) = f g) (g : G) :
    X.observation L (X.ρ g v) = rightTranslate g f := by
  rw [observation_ρ, show X.observation L v = f from funext hf]

theorem translateSpan_le_observation (hf : ∀ g, L (X.ρ g v) = f g) :
    translateSpan f ≤ (X.observation L).range :=
  translateSpan_le.mpr fun g => ⟨_, X.observation_ρ_of_eq v L hf g⟩

end FRep

theorem FiniteTranslates.of_coeff (hf : ∀ g, L (X.ρ g v) = f g) : FiniteTranslates f := by
  exact FiniteDimensional.of_injective _
    (Submodule.inclusion_injective (X.translateSpan_le_observation v L hf))

theorem translateRep_subquotient (hf : ∀ g, L (X.ρ g v) = f g) (h : FiniteTranslates f) :
    (translateRep h).IsSubquotient X := by
  let S : X.Subrep :=
    ⟨(translateSpan f).comap (X.observation L), fun g x hx => by
      change X.observation L (X.ρ g x) ∈ translateSpan f
      rw [FRep.observation_ρ]
      exact rightTranslate_mem_of_mem hx _⟩
  let p : (X.sub S).Hom (translateRep h) :=
    ⟨(X.observation L).restrict fun _ h => h,
      fun g => LinearMap.ext (fun _ => Subtype.ext (X.observation_ρ _ g _))⟩
  refine ⟨S, p, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := X.translateSpan_le_observation v L hf hy
  exact ⟨⟨x, hy⟩, rfl⟩

theorem translateRep_iso (hf : ∀ g, L (X.ρ g v) = f g)
    (hspan : Submodule.span k (Set.range fun g => X.ρ g v) = ⊤)
    (hsep : ∀ x, (∀ g, L (X.ρ g x) = 0) → x = 0) (h : FiniteTranslates f) :
    X.Iso (translateRep h) := by
  have he : ⊤ ≤ (translateSpan f).comap (X.observation L) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, X.observation_ρ_of_eq v L hf g]
    exact rightTranslate_mem f g
  let p : X →ₗ[k] (translateRep h) :=
    (X.observation L).codRestrict (translateSpan f) (fun _ => he Submodule.mem_top)
  have hp : Function.Bijective p := by
    refine ⟨(injective_iff_map_eq_zero p).mpr (fun x hx => hsep x ?_), ?_⟩
    · exact congrFun (congrArg Subtype.val hx)
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := X.translateSpan_le_observation v L hf hy
      exact ⟨x, rfl⟩
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective p hp)
    (fun g => LinearMap.ext (fun _ => Subtype.ext (X.observation_ρ _ g _)))⟩

theorem FRep.copies_has_coeff (τ : Module.Dual k (Module.End k X)) :
    ∃ (v : X.copies X.dim) (L : Module.Dual k (X.copies X.dim)),
      ∀ g, L ((X.copies X.dim).ρ g v) = τ (X.ρ g) := by
  let b : Module.Basis (Fin X.dim) k X := Module.finBasis k X
  refine ⟨b, τ.comp (b.constr k).toLinearMap, fun g => ?_⟩
  change τ (b.constr k (fun i => X.ρ g (b i))) = _
  exact congrArg τ (b.ext fun i => b.constr_basis ..)

variable (τ : Module.Dual k (Module.End k X))

theorem FiniteTranslates.of_matrix (hf : ∀ g, τ (X.ρ g) = f g) : FiniteTranslates f := by
  obtain ⟨v, L, h⟩ := X.copies_has_coeff τ
  exact .of_coeff _ v L fun g => (h g).trans (hf g)

theorem translateRep_subquotient_copies (hf : ∀ g, τ (X.ρ g) = f g) (h : FiniteTranslates f) :
    (translateRep h).IsSubquotient (X.copies X.dim) := by
  obtain ⟨v, L, he⟩ := X.copies_has_coeff τ
  exact translateRep_subquotient _ v L (fun g => (he g).trans (hf g)) _

theorem FRep.finiteTranslates_char : FiniteTranslates X.char :=
  .of_matrix X (LinearMap.trace k X) fun _ => rfl

end OAI.NumberTheory.Langlands
