module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Model
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Action
public import Mathlib.GroupTheory.Commensurable
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-!
# Levels for constructing slice models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets
open AlgebraicGeometry Analytic Exponential.Siegel
open CategoryTheory Function Filter Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

/-- Full-level transformations in this embedding. -/
def fullLevel (D : Loc g) : Level D where
  carrier := {e | ∃ γ : Gamma g, ∀ τ, (e τ).1 = γ.act τ.1}
  one_mem' := ⟨1, fun τ => (Gamma.one_act _).symm⟩
  mul_mem' := by
    rintro e f ⟨α, hα⟩ ⟨β, hβ⟩
    refine ⟨β * α, fun τ => ?_⟩
    rw [Equiv.Perm.mul_apply, hα, hβ, Gamma.mul_act _ _ τ.property.1]
  inv_mem' := by
    rintro e ⟨α, hα⟩
    refine ⟨α⁻¹, fun τ => ?_⟩
    obtain ⟨τ, rfl⟩ := e.surjective τ
    rw [show e⁻¹ (e τ) = τ from e.left_inv _, hα, ← Gamma.mul_act _ _ τ.property.1,
      mul_inv_cancel, Gamma.one_act]

lemma mem_fullLevel {D : Loc g} {e : Equiv.Perm (Dom D)} :
    e ∈ fullLevel D ↔ ∃ γ : Gamma g, ∀ τ, (e τ).1 = γ.act τ.1 := .rfl

/-- Conditions on the level needed for the existence and uniqueness theorem. -/
structure GoodLevel (D : Loc g) (Γ : Level D) : Prop where
  commensurable : Γ.Commensurable (fullLevel D)
  hol : ∀ e ∈ Γ, ∀ τ, HolAt e τ
  free : ∀ e ∈ Γ, ∀ τ, e τ = τ → e = 1
  cm : ∀ e ∈ Γ, ∀ τ : Dom D, IsCMPoint τ.1 → IsCMPoint (e τ).1

variable {ι : Type}

/-- Étale local coordinates over k centered at a point. -/
def LocalCoord {S : Var} (s : pts S) (y : pts S → (ι → ℂ)) : Prop :=
  y s = 0 ∧ ∃ z : ι → S.X.Raw,
    (∀ i, S.X.RegAt s.1.support (z i)) ∧
    S.π.Chart s.1.support (fun i => z i _) ∧
    y =ᶠ[𝓝 s] fun t i => t.1.eval (z i)

/-- Coordinates relative to which all theta ratios are algebraic functions over k. -/
structure ThetaFit (D : Loc g) (τ : Dom D) (y : Dom D → (ι → ℂ)) : Prop where
  zero : y τ = 0
  iso : HolIsoAt y τ
  relation (a b : TChar g) : θ₀ b τ.1 ≠ 0 →
    ∃ p : MvPolynomial (Option ι) qbar, p ≠ 0 ∧
      ∀ᶠ z in 𝓝 τ, MvPolynomial.aeval
        (fun i => i.elim (θ₀ a z.1 / θ₀ b z.1) (y z)) p = 0

/-- Slice model theorem: existence, uniqueness, subdomains algebraic,
point arithmetic, compatibility of local coordinates. -/
class Models : Prop where
  exists_model {g : ℕ} (D : Loc g) (Γ : Level D)
    (hne : (loc D).Nonempty) (hΓ : GoodLevel D Γ) :
    ∃ (S : Var) (u : Dom D → pts S), Model D Γ S u
  unique {g : ℕ} (D : Loc g) (Γ : Level D)
    (hne : (loc D).Nonempty) (hΓ : GoodLevel D Γ)
    {S T : Var} {u : _} {v : _} (hu : Model D Γ S u) (hv : Model D Γ T v) :
    ∃! e : S ≅ T, e.hom.pt ∘ u = v
  subdomain {g : ℕ} (D : Loc g) (Γ : Level D)
    (hΓ : GoodLevel D Γ) {S : Var} {u : _} (hu : Model D Γ S u)
    (E : Loc g) (hsub : loc E ⊆ loc D) (hne : (loc E).Nonempty) :
    ∃ (Z : Var) (i : Z ⟶ S),
      IsIntegral Z.X ∧ IsClosedImmersion i.hom ∧
      Set.range (u ∘ Set.inclusion hsub) = Set.range i.pt ∧
      ∀ τ : Dom E, topologicalKrullDim Z.X = cdim τ
  manifold {g : ℕ} (D : Loc g) : CManifold (Dom D)
  arithmetic {g : ℕ} (D : Loc g) (Γ : Level D)
    (hΓ : GoodLevel D Γ) {S : Var} {u : _} (hu : Model D Γ S u)
    (τ : Dom D) : Arith (u τ) ↔ IsArithmetic τ.1
  theta_fit {g : ℕ} (D : Loc g) (Γ : Level D)
    (hΓ : GoodLevel D Γ) {S : Var} {u : _} (hu : Model D Γ S u)
    (τ : Dom D) {ι : Type} [Finite ι] {y : pts S → (ι → ℂ)}
    (hy : LocalCoord (u τ) y) :
    ThetaFit D τ (y ∘ u)
  exists_coord (S : Var) [Smooth S.π] (s : pts S) (hs : Arith s) :
    ∃ y : pts S → (Fin (cdim s) → ℂ), LocalCoord s y
  arith_iff (S : Var) (s : pts S) :
    Arith s ↔ ∃ p : S.pt (Sp.pt (RingHom.id (↥qbar))),
      p.1.map (algebraMap _ ℂ) = s.1
