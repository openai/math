module

public import OAI.Yamabe.Degree.OrbitCompactness
import OAI.Yamabe.Degree.ClusterPersistence

namespace OAI

/-!
# Deformation of isolated clusters

Consider an equivariant Fredholm equation on an affine configuration space
with gauge action by a Lie group. Under the regularity conditions of our degree theory,
an isolated compact isolated solution set of zeros in the free quotient
persists as a cluster under perturbation. This is important to set up
the count: one need not prove global compactness of the perturbed problem.
No transversality of solutions or nonvanishing of degree is assumed (the cluster
may become empty!).

Orientations persist too, by determinant-line transport. Thus a
`OrientedEquation` isolated solution set extends to a neighborhood of the parameter in the perturbed family.
Furthermore one can do this starting with a compact parameter set (e.g., perturb
a path of equations).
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

omit [CompleteSpace X] [CompleteSpace Y] in
theorem reorient_self {f : X → Y} (o : OrientationField a f) : reorient o f = o :=
  reorient_self_of_persistence o

/-- Persistence and compactness for an isolated cluster and an equation deformation. -/
theorem OrientedEquation.deform {f : P → X → Y} {p : P} {k : Set X} {o : OrientationField a (f p)}
    (h : OrientedEquation a b (f p) k o)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hc : ∀ x ∈ k, ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt f w.1 w.2) :
    ∃ K : P → Set X, K p = k ∧ ∀ᶠ q in 𝓝 p,
      OrientedFamilyAt a b f K (fun r => reorient o (f r)) q :=
  OrientedEquation.deform_of_persistence h he hc

/-- Persistence in families, e.g. along a path. -/
theorem exists_deform_prod [T2Space T]
    {f : P × T → X → Y} {p : P} {s : Set T}
    {k : T → Set X} {o : ∀ t, OrientationField a (f (p,t))}
    (hs : IsCompact s)
    (h : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, OrientedFamilyAt a b (fun v => f (p,v)) k o u)
    (he : ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t), Equivariant a b (f q))
    (hc : ∀ t ∈ s, ∀ x ∈ k t, ∀ᶠ w in 𝓝 ((p,t),x), SmoothFamilyAt f w.1 w.2) :
    ∃ K : P × T → Set X, (∀ t, K (p,t) = k t) ∧ ∀ t ∈ s, ∀ᶠ q in 𝓝 (p,t),
      OrientedFamilyAt a b f K (fun r => reorient (o r.2) (f r)) q :=
  exists_deform_prod_of_persistence hs h he hc

/-- Without orientations or index. -/
theorem IsolatedLocus.deform {f : P → X → Y} {p : P} {k : Set X}
    (hk : IsolatedLocus a (f p) k) (ha : a.Regular)
    (hg : ∀ x ∈ k, (linearization a (f p) x).IsFredholm)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hc : ∀ x ∈ k, ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt f w.1 w.2) :
    ∃ K : P → Set X, K p = k ∧ ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f K q :=
  IsolatedLocus.deform_of_persistence hk ha hg he hc

/-- Given isolated clusters at all nearby parameters, and equivariance throughout,
the rest of the family property is open. -/
theorem OrientedFamilyAt.eventually
    {f : P → X → Y} {p : P} {k : P → Set X} {o : ∀ q, OrientationField a (f q)}
    (h : OrientedFamilyAt a b f k o p)
    (hk : ∀ᶠ q in 𝓝 p, IsolatedFamilyAt a f k q)
    (he : ∀ᶠ q in 𝓝 p, Equivariant a b (f q)) :
    ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f k o q :=
  OrientedFamilyAt.eventually_of_persistence h hk he

/-- Reorientation for two families that agree at a parameter. -/
theorem OrientedFamilyAt.reorientAt
    {f g : P → X → Y} {p : P} {k l : P → Set X} {o : ∀ q, OrientationField a (f q)}
    (h : OrientedFamilyAt a b f k o p)
    (hl : IsolatedFamilyAt a g l p)
    (hp : f p = g p) (hs : l p ⊆ k p)
    (hf : ∀ᶠ q in 𝓝 p, Equivariant a b (f q))
    (hg : ∀ᶠ q in 𝓝 p, Equivariant a b (g q))
    (hc : ∀ x ∈ l p, ∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt g w.1 w.2) :
    OrientedFamilyAt a b g l (fun r => reorient (o r) (g r)) p :=
  OrientedFamilyAt.reorientAt_of_persistence h hl hp hs hf hg hc

omit [CompleteSpace Y] [CompleteSpace X] in
theorem OrientedFamilyAt.eventually_orient_eq
    {f : P → X → Y} {p : P}
    {k l : P → Set X} {o o' : ∀ q, OrientationField a (f q)}
    (hk : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f k o q)
    (hl : ∀ᶠ q in 𝓝 p, OrientedFamilyAt a b f l o' q)
    (he : k p = l p)
    (ho : ∀ x ∈ k p, o p x = o' p x) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, ∀ᶠ y in 𝓝 x, o q y = o' q y :=
  OrientedFamilyAt.eventually_orient_eq_of_persistence hk hl he ho

end Yamabe.Degree

end

end OAI
