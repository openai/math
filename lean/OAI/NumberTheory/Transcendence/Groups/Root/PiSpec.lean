module

public import OAI.NumberTheory.Transcendence.Groups.Root.Defs
public import OAI.NumberTheory.Transcendence.Basic

/-!
# Recognition properties for the algebraic fundamental group

Over ℂ, and for groups defined over ℚ. For the latter, compatibility
with the Galois action and explicit realization via a reductive
quotient over ℚ, torus over algebraic numbers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {m : Type} [Fintype m] [DecidableEq m]
variable {H : Subgroup (GL m ℂ)}

namespace Frame

/-- Rational frame, resolving the rational reductive quotient and
computing classes there (the latter redundant by projection compatibility). -/
structure SplitModel (F : Frame G) : Prop where
  levi : DefinedOver ℚ (SetLike.coe F.L)
  torus : DefinedOver qbar (SetLike.coe F.T)
  cochar {ν} (h : IsCochar F.T ν) : EquivariantOver qbar ν
  projection :
    ∃ p : G →* F.L, Regular p ∧ RationalOn ℚ (fun g => (p g).val) ∧
      (∀ l, p (Subgroup.inclusion F.levi.le l) = l) ∧
      (∀ g, p g = 1 ↔ g.val ∈ unipotentRadical G) ∧
      ∀ ν : ℂˣ → G, IsCochar G (fun t => (ν t).val) →
      ∀ l : F.L,
        let ν' := fun t => (l * p (ν t) * l⁻¹).val
        (∀ t, ν' t ∈ F.T) →
        ∃ y : cocharacters F.T, y.val = cocharDeriv ν' ∧
          F.IsClass (fun t => (ν t).val) (QuotientAddGroup.mk y)

/-- The map on fundamental groups for p is specified by its action on classes. -/
def IsPiMap (F : Frame G) (p : H →* G) (E : Frame H)
    (f : E.PiOne →+ F.PiOne) : Prop :=
  ∀ ν : ℂˣ → H, ∀ x, E.IsClass (fun t => (ν t).val) x →
    F.IsClass (fun t => (p (ν t)).val) (f x)

structure Properties (F : Frame G) : Prop where
  change (E : Frame G) :
    ∃ e : F.PiOne ≃+ E.PiOne, ∀ ν x, F.IsClass ν x → E.IsClass ν (e x)
  conjugate {ν x} (h : F.IsClass ν x) {g} (hg : g ∈ G) :
    F.IsClass (fun t => g * ν t * g⁻¹) x
  galois (hG : DefinedOver ℚ (SetLike.coe G)) :
    (∀ σ : Gal(qbar/ℚ), ∃ τ : GalC, ∀ z : qbar, τ z.val = (σ z).val) ∧
    ∃ ρ : Gal(qbar/ℚ) →* AddMonoid.End F.PiOne,
      (∀ (σ : Gal(qbar/ℚ)) (τ : GalC), (∀ z : qbar, τ z.val = (σ z).val) →
        ∀ ν x, F.IsClass ν x → F.IsClass (twisted τ ν) (ρ σ x)) ∧
      ∀ ν x, F.IsClass ν x →
        F.dGroup ν = AddSubgroup.closure (Set.range (fun σ => ρ σ x))
  splitModel (hG : DefinedOver ℚ (SetLike.coe G)) : ∃ E : Frame G, E.SplitModel
  isogeny
    {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (GL m ℂ)} {p : H →* G}
    (hp : Isogeny p) (E : Frame H) :
    (∃! f, F.IsPiMap p E f) ∧ ∀ f, F.IsPiMap p E f →
      Injective f ∧
      Nonempty (Multiplicative (F.PiOne ⧸ f.range) ≃* p.ker) ∧
      ∀ ν x, F.IsClass ν x → (Lifts p ν ↔ x ∈ f.range)

end Frame

class PiTheory : Prop extends RootBridge where
  properties {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    (F : Frame G) : F.Properties

end OAI.NumberTheory.Transcendence.Groups.Root
