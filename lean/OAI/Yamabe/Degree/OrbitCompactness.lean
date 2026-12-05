module

public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Degree.UpperCompactness
public import OAI.Yamabe.Degree.FamilyContinuity

namespace OAI

/-!
# Persistence of upper compactness for quotient families

We will often have compactness modulo gauge, and local analytic information
upstairs. The lemmas here allow one to extend such information through nearby fibers,
up to change of gauge. In particular if one has gauge-invariant local information
it extends uniformly to nearby fibers.
-/

public section

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace Yamabe.Degree

open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

omit [LieGroup G] [CompleteSpace X] in
/-- Transfer information in a neighborhood upstairs to an orbit-space neighborhood,
using openness of the quotient map. -/
theorem eventually_rep {p : P} {x : X} {r : P → X → Prop}
    (h : ∀ᶠ w in 𝓝 (p,x), r w.1 w.2) :
    ∀ᶠ z in 𝓝 (p,a.orbitProjection x), ∃ y, a.orbitProjection y = z.2 ∧ r z.1 y := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [prod_mem_nhds hU (a.isOpenMap_q.image_mem_nhds hV)]
  rintro ⟨q,y⟩ ⟨hq,x',hx',hxy⟩
  exact ⟨_,hxy,hUV (show (q,x') ∈ U ×ˢ V from ⟨hq,hx'⟩)⟩

omit [LieGroup G] [CompleteSpace X] in
theorem UpperCompact.eventually_exists_rep {p : P} {k : P → Set X} {r : P → X → Prop}
    (h : UpperCompact (fun q => a.orbitProjection '' k q) p)
    (hr : ∀ x ∈ k p, ∀ᶠ w in 𝓝 (p,x), r w.1 w.2) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, ∃ g, r q (a.act g x) := by
  have hu : ∀ᶠ q in 𝓝 p, ∀ z ∈ a.orbitProjection '' k q, ∃ y, a.orbitProjection y = z ∧ r q y := by
    apply h.eventually_forall
    rintro _ ⟨x,hx,rfl⟩
    exact eventually_rep (hr x hx)
  filter_upwards [hu] with q hq x hx
  obtain ⟨y,hy,hry⟩ := hq _ ⟨x,hx,rfl⟩
  obtain ⟨g,rfl⟩ := a.q_eq_q.mp hy.symm
  exact ⟨_,hry⟩

omit [LieGroup G] [CompleteSpace X] in
theorem UpperCompact.eventually_invariant {p : P} {k : P → Set X} {r : P → X → Prop}
    (h : UpperCompact (fun q => a.orbitProjection '' k q) p)
    (hr : ∀ x ∈ k p, ∀ᶠ w in 𝓝 (p,x), r w.1 w.2)
    (hi : ∀ᶠ q in 𝓝 p, ∀ x, r q x → ∀ g, r q (a.act g x)) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, r q x := by
  filter_upwards [h.eventually_exists_rep hr,hi] with q hq hqi x hx
  obtain ⟨g,hg⟩ := hq x hx
  simpa only [a.inv_act_act] using hqi _ hg g⁻¹

omit [NormedSpace ℝ Y] [CompleteSpace Y] [LieGroup G] [CompleteSpace X] in
/-- Inclusion of isolated clusters at a fiber persists locally. -/
theorem IsolatedFamilyAt.eventually_subset
    {f : P → X → Y} {p : P} {k l : P → Set X}
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f k q)
    (hl : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f l q)
    (he : k p ⊆ l p) :
    ∀ᶠ q in 𝓝 p, k q ⊆ l q := by
  have h := hk.self_of_nhds.upper.eventually_exists_rep
    (r := fun q x => f q x = 0 → x ∈ l q)
    (fun x hx => hl.self_of_nhds.isol_joint x (he hx))
  filter_upwards [h,hk,hl] with q hq hqk hql
  intro x hx
  obtain ⟨g,hg⟩ := hq x hx
  simpa only [a.inv_act_act] using hql.stable g⁻¹ (hg (hqk.zero _ (hqk.stable g hx)))

omit [NormedSpace ℝ Y] [CompleteSpace Y] [LieGroup G] [CompleteSpace X] in
/-- Uniqueness of continuation of a cluster. -/
theorem IsolatedFamilyAt.eventually_eq
    {f : P → X → Y} {p : P} {k l : P → Set X}
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f k q)
    (hl : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f l q)
    (he : k p = l p) :
    k =ᶠ[𝓝 p] l := by
  filter_upwards [IsolatedFamilyAt.eventually_subset hk hl he.subset,
    IsolatedFamilyAt.eventually_subset hl hk he.symm.subset]
  exact fun _ h h' => h.antisymm h'

/-- Reorient, by pair-orientation transport along straight segments.
Mathematically meaningful when segments are good. -/
@[expose] noncomputable def reorient {f : X → Y} (o : OrientationField a f) (g : X → Y) : OrientationField a g :=
  fun x => OperatorPair.segmentTransport (linearization a f x) (linearization a g x) (o x)

end Yamabe.Degree

end

end OAI
