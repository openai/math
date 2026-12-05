module

public import OAI.Yamabe.Degree.AbsoluteCount
import OAI.Yamabe.Degree.UpperCompactness

namespace OAI

/-!
# Cutting isolated solution sets by stronger equations
-/

public section

set_option autoImplicit false

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {i : ℤ} {f : X → Y} {K : Set X}
variable {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
variable {b' : SmoothRepresentation G Y'} {f' : X → Y'}

variable {P : Type*} [TopologicalSpace P] {p : P}

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem upperCompact_zeros {f : P → X → Y} {K : P → Set X}
    (he : ∀ q, Equivariant a b (f q)) (hc : Continuous (Function.uncurry f))
    (hk : UpperCompact (fun q => a.orbitProjection '' K q) p) :
    UpperCompact (fun q => a.orbitProjection '' zeros (f q) (K q)) p := by
  -- Descend the closed condition to orbits.
  let V (p : P) : Set a.OrbitSpace := a.orbitProjection '' {x | f p x = 0}
  have hv (p x) : a.orbitProjection x ∈ V p ↔ f p x = 0 := by
    constructor
    · rintro ⟨y, (hy : f p y = 0), hxy⟩
      obtain ⟨g, rfl⟩ := a.q_eq_q.mp hxy
      rw [he p g, hy, map_zero]
    · exact fun h => ⟨x, h, rfl⟩
  have ho : IsOpen {w : P × a.OrbitSpace | w.2 ∉ V w.1} := by
    let π : P × X → P × a.OrbitSpace := Prod.map id a.orbitProjection
    have op : IsOpenMap π := IsOpenMap.id.prodMap a.isOpenMap_q
    have h : {w : P × a.OrbitSpace | w.2 ∉ V w.1} = π '' {w | Function.uncurry f w ≠ 0} := by
      apply Subset.antisymm
      · rintro ⟨p, y⟩ hy
        obtain ⟨x, rfl⟩ := a.surjective_q y
        exact ⟨(p,x), (hv p x).not.mp hy, rfl⟩
      · rintro _ ⟨⟨p,x⟩, hn, rfl⟩
        exact (hv p x).not.mpr hn
    rw [h]
    exact op _ (isOpen_ne_fun hc continuous_const)
  have h : (fun q => a.orbitProjection '' zeros (f q) (K q)) =
      fun q => a.orbitProjection '' (K q) ∩ V q := by
    funext q
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, (hv q x).mpr hx.2⟩
    · rintro _ ⟨⟨x,hx,rfl⟩,hx'⟩
      exact ⟨x, ⟨hx, (hv q x).mp hx'⟩, rfl⟩
  rw [h]
  exact hk.inter fun x _ hn => ho.mem_nhds hn

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
theorem isolatedFamilyAt_zeros {f : P → X → Y} {K : P → Set X}
    (he : ∀ q, Equivariant a b (f q)) (hc : Continuous (Function.uncurry f))
    (hs : a.Stable (K p))
    (hf : ∀ x ∈ K p, a.Free x)
    (hk : UpperCompact (fun q => a.orbitProjection '' K q) p)
    (hi : ∀ x ∈ K p, f p x = 0 → ∀ᶠ w : P × X in 𝓝 (p,x), f w.1 w.2 = 0 → w.2 ∈ K w.1) :
    IsolatedFamilyAt a f (fun q => zeros (f q) (K q)) p := by
  have hu := upperCompact_zeros he hc hk
  have hj : ∀ x ∈ zeros (f p) (K p), ∀ᶠ w : P × X in 𝓝 (p,x),
      f w.1 w.2 = 0 → w.2 ∈ zeros (f w.1) (K w.1) := by
    intro x hx
    filter_upwards [hi x hx.1 hx.2] with w hw
    exact fun h => ⟨hw h, h⟩
  refine
    { stable := ?_
      zero := fun _ hx => hx.2
      free := fun _ hx => hf _ hx.1
      compact := hu.1
      isolated := ?_
      isol_joint := hj
      upper := hu }
  · intro g x hx
    refine ⟨hs g hx.1, ?_⟩
    change f p (a.act g x) = 0
    rw [he p g, show f p x = 0 from hx.2, map_zero]
  · intro x hx
    have ht : Tendsto (Prod.mk p) (𝓝 x) (𝓝 (p,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ht.eventually (hj x hx)

omit [NormedSpace ℝ Y] [CompleteSpace Y] [LieGroup G] [CompleteSpace X] [CompleteSpace Y'] in
theorem IsolatedFamilyAt.zeros {f : P → X → Y} {g : P → X → Y'} {K : P → Set X}
    (h : IsolatedFamilyAt a f K p)
    (he : ∀ q, Equivariant a b' (g q)) (hc : Continuous (Function.uncurry g))
    (hs : ∀ q x, g q x = 0 → f q x = 0) :
    IsolatedFamilyAt a g (fun q => zeros (g q) (K q)) p := by
  refine isolatedFamilyAt_zeros he hc h.stable h.free h.upper ?_
  intro x hx _
  filter_upwards [h.isol_joint x hx] with w hw
  exact fun h => hw (hs _ _ h)

end Yamabe.Degree

end

end OAI
