module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Finite and unramified covers — assembly spec

Basic surface geometry, to support e.g. finite monodromy throughout
*Arithmetic estimates* §C and *p-adic Schanuel* §9. API `Hull` for:

* Holomorphic local homeomorphisms; local powers.
* Coverings and lifting in the surface setting. In particular universality of the
  plane presentations in `Model`. Can descend surface structure along a regular
  cover.
* `FiniteHol` (holomorphic, proper with finite fibers, needn't be surjective).
  Discrete branch locus. Generic fiber degree when base connected; also a
  compact-source variant for not necessarily finite maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Set Filter

section
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]

def branchValues (p : T → S) : Set S :=
  p '' {x | ¬ ∃ u ∈ 𝓝 x, InjOn p u}

variable [ChartedSpace ℂ T] [ChartedSpace ℂ S]

structure FiniteHol (p : T → S) : Prop where
  hol : Hol p
  proper : IsProperMap p
  finite : ∀ x, (p ⁻¹' {x}).Finite
end

class Hull : Prop where
  simply_plane (k : Kind) : SimplyConnectedSpace k.Plane
  model_reg
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} : Model k p → Reg p
  reg
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [SimplyConnectedSpace T] {p : T → S} :
    IsCoveringMap p → Function.Surjective p → Reg p
  holAt_cancel
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {f : U → T} {p : T → S} {x : U} :
    ContinuousAt f x → HolAt p (f x) → (∃ u ∈ 𝓝 (f x), InjOn p u) →
    HolAt (p ∘ f) x → HolAt f x
  hol_cancel
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {f : U → T} {p : T → S} :
    Hol p → IsLocalHomeomorph p → Continuous f → Hol (p ∘ f) → Hol f
  deck_hol
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    Hol p → IsCoveringMap p → ∀ γ : deck p, Hol γ.val
  deck_ext
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    Reg p → ∀ {γ δ : deck p} {x : T}, γ.val x = δ.val x → γ = δ
  deck_finite
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    Reg p → (∀ x, (p ⁻¹' {x}).Finite) → Finite (deck p)
  card_deck
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} : Reg p → Nat.card (deck p) = fiberDegree p
  lift
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [SimplyConnectedSpace U] {p : T → S} {f : U → S} :
    Hol p → IsCoveringMap p → Hol f → ∀ {x : U} {t : T}, p t = f x →
    ∃ g, Hol g ∧ g x = t ∧ p ∘ g = f
  lift_tile
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    Hol p → ∀ (c : Tile S), IsCoveringMapOn p c.target →
    SimplyConnectedSpace c.source → ∀ {z t}, z ∈ c.source → p t = c z →
    ∃ d : Tile T, d.source = c.source ∧ d z = t ∧ EqOn (p ∘ d) c c.source
  ncard_cover
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace S] {p : T → S} :
    IsCoveringMap p → ∀ x, (p ⁻¹' {x}).ncard = fiberDegree p
  proper_cover
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    IsCoveringMap p → (∀ x, (p ⁻¹' {x}).Finite) → IsProperMap p
  reg_between
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [ConnectedSpace T] {p : U → S} {b : T → S} {q : U → T} :
    Reg p → IsCoveringMap b → Continuous q → (∀ x, b (q x) = p x) → Reg q
  descend_deck
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : U → S} {b : T → S} {q : U → T} :
    Reg p → Reg b → Continuous q → (∀ x, b (q x) = p x) →
    ∃ ψ : deck p →* deck b,
      (∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x)) ∧ Function.Surjective ψ
  power
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} {x : T} :
    HolAt p x → (¬ ∀ᶠ y in 𝓝 x, p y = p x) →
    ∀ (c : Tile S), 0 ∈ c.source → p x = c 0 →
    ∃ (n : ℕ) (d : Tile T), 0 < n ∧ 0 ∈ d.source ∧ d 0 = x ∧
      ∀ z ∈ d.source, z^n ∈ c.source ∧ p (d z) = c (z^n)
  finiteHol
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace T] {p : T → S} :
    Hol p → IsProperMap p → (∃ x y, p x ≠ p y) → FiniteHol p
  comp
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} {q : U → T} :
    FiniteHol p → FiniteHol q → FiniteHol (p ∘ q)
  isOpenMap
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} : FiniteHol p → IsOpenMap p
  surj
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace S] [Nonempty T] {p : T → S} :
    FiniteHol p → Function.Surjective p
  closed_branch
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} :
    FiniteHol p → IsClosed (branchValues p) ∧ IsDiscrete (branchValues p)
  finite_branch
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace S] {p : T → S} :
    FiniteHol p → (branchValues p).Finite
  cover
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} : FiniteHol p → IsCoveringMapOn p (branchValues p)ᶜ
  degree_pos
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace S] [Nonempty T] {p : T → S} :
    FiniteHol p → 0 < fiberDegree p
  ncard_le
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace S] {p : T → S} :
    FiniteHol p → ∀ x, (p ⁻¹' {x}).ncard ≤ fiberDegree p
  ncard
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace S] {p : T → S} :
    FiniteHol p → ∀ {x}, x ∉ branchValues p → (p ⁻¹' {x}).ncard = fiberDegree p
  degree_comp
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [PreconnectedSpace S] [PreconnectedSpace T]
      {p : T → S} {q : U → T} :
    FiniteHol p → FiniteHol q →
    fiberDegree (p ∘ q) = fiberDegree p * fiberDegree q
  quotient_surface
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [T2Space T] {p : S → T} :
    Reg p → (∀ γ : deck p, Hol γ.val) → ∃ _ : ChartedSpace ℂ T, IsSurface T ∧ Hol p
  cover_compact
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace T] {p : T → S} :
    Hol p → (branchValues p).Finite ∧ IsCoveringMapOn p (branchValues p)ᶜ
  generic_degree
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [CompactSpace T] [PreconnectedSpace S] {p : T → S} :
    Hol p → ∀ {x}, x ∉ branchValues p →
      (p ⁻¹' {x}).Finite ∧ (p ⁻¹' {x}).ncard = fiberDegree p
  deriv_ne
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : T → S} {c : Tile T} {d : Tile S} {z : ℂ} :
    HolAt p (c z) → z ∈ c.source → p (c z) ∈ d.target →
    (∃ u ∈ 𝓝 (c z), InjOn p u) → deriv (d.symm ∘ p ∘ c) z ≠ 0
  factor_universal
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [SimplyConnectedSpace U] {p : U → S} {b : T → S} :
    Reg p → Hol p → Reg b → Hol b →
    ∃ (q : U → T) (ψ : deck p →* deck b),
      Reg q ∧ Hol q ∧ (∀ x, b (q x) = p x) ∧
      Function.Surjective ψ ∧ (∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
