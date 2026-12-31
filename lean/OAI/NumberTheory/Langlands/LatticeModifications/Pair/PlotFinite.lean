module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RiseAPI
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Finite reduction for plotting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac Topology
open Filter


/-- Simultaneous linear readings by finite approximation. -/
theorem linear_table {T V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : T → V} {d : T → ℝ}
    (h : ∀ s : Finset T, ∃ f : ℕ → V →ₗ[ℝ] ℝ,
      ∀ i ∈ s, Tendsto (fun n => f n (v i)) atTop (𝓝 (d i))) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ i, f (v i) = d i := by
  let p := Finsupp.linearCombination ℝ v
  let q := Finsupp.linearCombination ℝ d
  have ker : p.ker ≤ q.ker := by
    intro a ha
    obtain ⟨f, hf⟩ := h a.support
    change p a = 0 at ha
    change q a = 0
    refine tendsto_nhds_unique (f := fun n => f n (p a)) (l := atTop) ?_ ?_
    · simp only [p, q, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      exact tendsto_finsetSum _ fun i hi => tendsto_const_nhds.smul (hf i hi)
    · simp [ha]
  let e := p.quotKerEquivRange
  obtain ⟨f, hf⟩ := ((p.ker.liftQ q ker).comp e.symm.toLinearMap).exists_extend
  have fact (a) : f (p a) = q a := by
    have := LinearMap.congr_fun hf (e (p.ker.mkQ a))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at this
    exact this
  exact ⟨f, fun i => by simpa [p, q] using fact (Finsupp.single i 1)⟩

namespace Deal

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall.{u} S} {y : Hall.{v} S} {M : Type} [GeneralizedBooleanAlgebra M]

/-- A pairing target in the interpolation statement. -/
structure Endpoint (d : Deal x y M) (bank : Bank S) where
  z : Hall.{w} S
  d' : Deal z y M
  e : Booth z
  h : Landing S
  p : Port x h
  q : Port z h
  χ : h.cat → ℝ
  L : ℝ
  good : d'.Good bank
  booth : e.Good
  display : Booth z
  clearance : display = e ∨ z.Covers
  overlap : Overlap d d' display p q
  bounded : h.Bounded χ
  quote : Quotes bank e.station (χ ∘ q.obj) L

variable {d : Deal x y M} {bank : Bank S} {Ω : M}

/-- Both demands. -/
inductive Demand (d : Deal x y M) (bank : Bank S) (Ω : M)
| atom (i) (a : d.swap.OfferAt i) (ha : d.swap.Offered Ω a)
| pair (p : Endpoint.{u,v,w} d bank)

def Demand.read : Demand d bank Ω → x.cat → ℝ
  | .atom i .. => (x.atom i).euler
  | .pair p => p.χ ∘ p.p.obj

def Demand.value (b : Booth y) (ψ : y.cat → ℝ) : Demand d bank Ω → ℝ
  | .atom _ a _ => ψ (y.cat.unpack a.tgt)
  | .pair p => p.d'.pair p.e b (p.χ ∘ p.q.obj) ψ Ω

def Demand.atoms : Demand d bank Ω → Set x.ix
  | .atom i .. => {i}
  | .pair p => Set.range p.p.idx

def Demand.endpoints :
    Demand.{u,v,w} d bank Ω → Set (Endpoint.{u,v,w} d bank)
  | .atom .. => ∅
  | .pair p => {p}

/-- A finite plot test. Takes a finite atom set and finite endpoints whose
overlap atoms are included; gives a sequence of linear forms. -/
def PlotTest (d : Deal x y M) (bank : Bank S)
    (b : Booth y) (ψ : y.cat → ℝ) (Ω : M) : Prop :=
  ∀ (s : Finset x.ix) (t : Finset (Endpoint.{u,v,w} d bank)),
    (∀ p ∈ t, ∀ i, p.p.idx i ∈ s) →
    ∃ f : ℕ → (x.cat → ℝ) →ₗ[ℝ] ℝ,
      (∀ i ∈ s, ∀ a : d.swap.OfferAt i, d.swap.Offered Ω a →
        Tendsto (fun n => f n (x.atom i).euler) atTop (𝓝 (ψ (y.cat.unpack a.tgt)))) ∧
      (∀ p ∈ t, Tendsto (fun n => f n (p.χ ∘ p.p.obj)) atTop
        (𝓝 (p.d'.pair p.e b (p.χ ∘ p.q.obj) ψ Ω)))

theorem Demand.finite_atoms (a : Demand d bank Ω) : a.atoms.Finite := by
  cases a with
  | atom => exact Set.finite_singleton _
  | pair p =>
    have : Finite p.h.shape.Label := p.overlap.projects.ok.finite
    exact Set.finite_range _

theorem Demand.finite_endpoints (a : Demand d bank Ω) : a.endpoints.Finite := by
  cases a with
  | atom => exact Set.finite_empty
  | pair => exact Set.finite_singleton _

theorem PlotTest.build {b : Booth y} {ψ : y.cat → ℝ} (h : PlotTest.{u,v,w} d bank b ψ Ω) :
    ∃ f, Plotting.{u,v,w} d bank b ψ Ω f := by
  suffices ∃ f : (x.cat → ℝ) →ₗ[ℝ] ℝ,
      ∀ a : Demand.{u,v,w} d bank Ω, f a.read = a.value b ψ by
    obtain ⟨f, hf⟩ := this
    refine ⟨f, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i r hr
      exact hf (.atom i r hr)
    · intro z d' e l p q χ L good booth overlap bounded quoted
      exact hf (.pair ⟨z, d', e, l, p, q, χ, L, good, booth, e, Or.inl rfl, overlap, bounded, quoted⟩)
    · intro z d' display e l p q χ L covers good booth overlap bounded quoted
      exact hf (.pair ⟨z, d', e, l, p, q, χ, L, good, booth, display, Or.inr covers, overlap, bounded, quoted⟩)
  apply linear_table
  intro s
  have ha := s.finite_toSet.biUnion fun a _ => a.finite_atoms
  have he := s.finite_toSet.biUnion fun a _ => a.finite_endpoints
  have incl : ∀ p ∈ he.toFinset, ∀ i, p.p.idx i ∈ ha.toFinset := by
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop]
    rintro p ⟨a, ha', hp⟩ i
    refine ⟨a, ha', ?_⟩
    cases a with
    | atom => cases hp
    | pair q =>
      change p = q at hp
      subst q
      exact ⟨i, rfl⟩
  obtain ⟨f, hf, hf'⟩ := h _ _ incl
  refine ⟨f, ?_⟩
  intro a ha'
  cases a with
  | atom i r hr =>
    exact hf i (ha.mem_toFinset.mpr (Set.mem_biUnion ha' rfl)) r hr
  | pair p => exact hf' p (he.mem_toFinset.mpr (Set.mem_biUnion ha' rfl))

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
