module

public import Mathlib.Topology.ContinuousMap.Compact

namespace OAI

/-!
Utilities for continuous currying out of a compact parameter.
-/

public section

open Topology Filter Function Set

noncomputable section
namespace Yamabe.Manifolds

variable {K F : Type*} [TopologicalSpace K]

open Classical in
/-- A function as a continuous function, or zero as fallback. -/
def toContinuousMap [TopologicalSpace F] [Zero F] (f : K → F) : C(K, F) :=
  if h : Continuous f then ⟨f, h⟩ else .const K 0

section
variable [TopologicalSpace F] [Zero F] {f : K → F}

theorem toContinuousMap_eval (h : Continuous f) (k : K) :
    toContinuousMap f k = f k := by simp [toContinuousMap, h]

theorem toContinuousMap_eq_iff (h : Continuous f) (g : C(K, F)) :
    toContinuousMap f = g ↔ ∀ k, f k = g k :=
  ⟨fun e k => by rw [← e, toContinuousMap_eval h], fun e => by ext k; rw [toContinuousMap_eval h, e]⟩

@[simp] theorem toContinuousMap_coe (g : C(K, F)) : toContinuousMap g = g := by ext k; rw [toContinuousMap_eval g.continuous]

end

section
variable [TopologicalSpace F]

/-- Exponential law, local form. No separation assumption is needed. -/
theorem tendsto_curry {I : Type*} {l : Filter I} {f : I → C(K,F)} {g : C(K,F)}
    (h : ∀ k, Tendsto (fun p : I × K => f p.1 p.2) (l ×ˢ 𝓝 k) (𝓝 (g k))) :
    Tendsto f l (𝓝 g) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.mpr ?_
  intro A hA U hU hu
  have : ∀ᶠ p in l ×ˢ 𝓝ˢ A, f p.1 p.2 ∈ U := by
    rw [hA.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    exact fun k hk => h k (hU.mem_nhds (hu hk))
  exact this.curry.mono fun _ h => fun _ hk => h.self_of_nhdsSet _ hk

theorem tendsto_toContinuousMap [Zero F] {I : Type*} {l : Filter I} {f : I → K → F} {g : K → F}
    (hf : ∀ᶠ i in l, Continuous (f i))
    (hg : Continuous g)
    (h : ∀ k, Tendsto (uncurry f) (l ×ˢ 𝓝 k) (𝓝 (g k))) :
    Tendsto (fun i => toContinuousMap (f i)) l (𝓝 (toContinuousMap g)) := by
  apply tendsto_curry
  intro k
  rw [toContinuousMap_eval hg]
  exact (h k).congr' <| (tendsto_fst.eventually hf).mono fun _ e => (toContinuousMap_eval e _).symm

end

section

variable [TopologicalSpace F] {X : Type*} [TopologicalSpace X] {s : Set X}

theorem continuousOn_curry {f : X → C(K,F)}
    (h : ContinuousOn (fun p : X × K => f p.1 p.2) (s ×ˢ univ)) :
    ContinuousOn f s := by
  intro x hx
  apply tendsto_curry
  intro k
  have := h (x := (x,k)) ⟨hx, trivial⟩
  rwa [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] at this

theorem continuous_same {f : X → K → F}
    (h : ContinuousOn (uncurry f) (s ×ˢ univ)) {x} (hx : x ∈ s) :
    Continuous (f x) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)

theorem continuousOn_toContinuousMap [Zero F] {f : X → K → F}
    (h : ContinuousOn (uncurry f) (s ×ˢ univ)) :
    ContinuousOn (fun x => toContinuousMap (f x)) s :=
  continuousOn_curry (h.congr fun _ p => toContinuousMap_eval (continuous_same h p.1) _)

end

end Yamabe.Manifolds

end

end

end OAI
