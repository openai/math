module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalDefs
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMap

/-!
# Transfer local predicates along representation isomorphisms

Also elementary twist identities.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace RepTwist

variable {R G : Type*} [CommRing R] [Group G]

lemma one (π : Rep R G) : π.twist 1 = π := by
  have h : π.twistRep 1 = π.ρ :=
    DFunLike.ext _ _ fun g => one_smul R _
  exact congrArg Rep.of h

lemma mul (π : Rep R G) (χ η : G →* R) :
    (π.twist χ).twist η = π.twist (η * χ) := by
  have h : (π.twist χ).twistRep η = π.twistRep (η * χ) :=
    DFunLike.ext _ _ fun g => smul_smul (η g) (χ g) (π.ρ g)
  exact congrArg Rep.of h

end RepTwist

namespace GLq

variable {q : Primes} (π : Rep.{0} ℂ (GLq q))

lemma twist_one_eq : twist π 1 = π := RepTwist.one π

lemma twist_twist_eq (χ η : X q) :
    twist (twist π χ) η = twist π (η * χ) :=
  RepTwist.mul π _ _

/-- Equivalent modulo unramified twists. -/
def URTwist (σ : Rep.{0} ℂ (GLq q)) : Prop :=
  ∃ χ, iner q χ = 1 ∧ σ.IsEquiv (twist π χ)

@[refl]
lemma URTwist.refl : URTwist π π :=
  ⟨1, map_one _, by rw [twist_one_eq]⟩

variable {π} {σ τ : Rep.{0} ℂ (GLq q)}

@[symm]
lemma URTwist.symm (h : URTwist π σ) : URTwist σ π := by
  obtain ⟨χ, hi, he⟩ := h
  have e : (twist σ χ⁻¹).IsEquiv (twist (twist π χ) χ⁻¹) := he.twist _
  rw [twist_twist_eq, inv_mul_cancel, twist_one_eq] at e
  exact ⟨χ⁻¹, by rw [map_inv, hi, inv_one], e.symm⟩

lemma URTwist.trans (h : URTwist π σ) (h' : URTwist σ τ) : URTwist π τ := by
  obtain ⟨χ, hi, he⟩ := h
  obtain ⟨ψ, hi', he'⟩ := h'
  refine ⟨ψ * χ, by rw [map_mul, hi, hi', one_mul], ?_⟩
  rw [← twist_twist_eq]
  exact he'.trans (he.twist _)

lemma Super.congr (h : Super π) (e : π.IsEquiv σ) : Super σ := by
  intro α β f
  exact (map_eq_zero_iff (e.equiv.preHom _) (e.equiv.preHom _).injective).mp (h _ _ _)


lemma IsPS.congr {α β} (h : IsPS π α β) (e : π.IsEquiv σ) : IsPS σ α β :=
  e.symm.trans h

lemma IsSt.congr {χ} (h : IsSt π χ) (e : π.IsEquiv σ) : IsSt σ χ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(e.equiv.preHom _).symm f, by simpa⟩

lemma HasParam.congr {α β} (h : HasParam π α β) (e : π.IsEquiv σ) : HasParam σ α β :=
  Or.imp (fun p => p.congr e) (fun p => ⟨p.1.congr e, p.2⟩) h

lemma IsCentral.congr {χ} (h : IsCentral π χ) (e : π.IsEquiv σ) : IsCentral σ χ := by
  intro u v
  obtain ⟨v, rfl⟩ := e.equiv.surjective v
  rw [← e.equiv.map_ρ, h, map_smul]


end GLq
end OAI.NumberTheory.Transcendence.Modularity
