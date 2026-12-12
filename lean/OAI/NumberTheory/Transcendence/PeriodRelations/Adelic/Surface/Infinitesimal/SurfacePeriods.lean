module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.NoetherLefschetz
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Additional results on surface periods

Both lemmas in paper 2 §Distance to the Noether--Lefschetz locus:
* lem:surface-transverse
* lem:surface-rank

See `AdelicRanks` for conventions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Function Module Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface

open Betti

namespace Deg

variable (n : Deg)

/-- The family of surfaces over U: incidence subspace in U × projective space. -/
def incidence (U : Set n.Space) : Set (n.Space × n.PP.pt idC) :=
  {x | x.1 ∈ U ∧ x.2 ∈ Set.range ((n.eqn x.1).ι.an idC)}

def inclusion (U : Set n.Space) (s : n.Space) (hs : s ∈ U) :
    C((n.X s).pt idC, n.incidence U) where
  toFun x := ⟨(s, (n.eqn s).ι.an idC x), hs, x, rfl⟩
  continuous_toFun :=
    (continuous_const.prodMk ((n.eqn s).ι.an idC).continuous).subtype_mk _

abbrev H (s : n.Space) := cohom ℂ ((n.X s).pt idC) 2

abbrev Row := ∀ s : n.Space, n.H s →ₗ[ℂ] (Fin n.p → ℂ)

abbrev Sec := ∀ s : n.Space, n.H s

def complexify (s : n.Space) : H2 (n.X s) →ₗ[ℝ] n.H s :=
  extendH ℝ ℂ _ 2

/-- Section locally given by restriction, i.e., flat germ. -/
def Flat (s : n.Space) (x : n.Sec) : Prop :=
  ∃ U ∈ 𝓝 s, ∃ ξ : cohom ℂ (n.incidence U) 2,
    ∀ t (ht : t ∈ U), x t = pullH ℂ (n.inclusion U t ht) 2 ξ

/-- Local holomorphic frame of the Hodge quotient in coordinates. -/
def QuotientFrame (s : n.Space) (L : n.Row) : Prop :=
  ∀ᶠ t in 𝓝 s, n.Good t ∧
    LinearMap.ker (L t) = filOne (n.X t) ∧ Surjective (L t) ∧
    ∀ x : n.Sec, n.Flat t x → DifferentiableAt ℂ (fun u => L u (x u)) t

def Vrat (s : n.Space) : Submodule ℚ (H2 (n.X s)) :=
  Submodule.span ℚ (n.primitive s : Set _)

def primC (s : n.Space) : Submodule ℂ (n.H s) :=
  Submodule.span ℂ (n.complexify s '' (n.primitive s : Set _))

def Primitive11 (s : n.Space) (w : H2 (n.X s)) : Prop :=
  pairing _ (n.hyperplane s) w = 0 ∧ w ∈ hdg _

/-- A primitive (1,1) tuple giving surjective derivative. -/
def IsTransverse {ι : Type} (s : n.Space) (w : ι → H2 (n.X s)) : Prop :=
  (∀ i, n.Primitive11 s (w i)) ∧
  ∀ L : n.Row, n.QuotientFrame s L →
    ∀ (x : ι → n.Sec), (∀ i, n.Flat s (x i) ∧ x i s = n.complexify s (w i)) →
      Surjective (fun v i => fderiv ℂ (fun u => L u (x i u)) s v)

/-- Local flat sections and period coordinates exist. -/
structure LocalFacts (s : n.Space) : Prop where
  basis : ∃ b : Basis (Fin n.b) ℤ (n.primitive s),
    let a := (n.primitive s).subtype ∘ b
    LinearIndependent ℝ a ∧
    Submodule.span ℚ (Set.range a) = n.Vrat s ∧
    Submodule.span ℝ (Set.range a) = LinearMap.ker (pairing _ (n.hyperplane s))
  baseChange : IsBaseChange ℂ (n.complexify s)
  embed (U) (hs : s ∈ U) : Topology.IsEmbedding (n.inclusion U s hs)
  neighborhoods : ∀ U ∈ 𝓝 s, ∃ V ∈ 𝓝 s, V ⊆ U ∧
    ∀ t (ht : t ∈ V),
      Bijective (pullH ℂ (n.inclusion V t ht) 2)
  flat (ξ : n.H s) : ∃ x, n.Flat s x ∧ x s = ξ
  uniq (x y : n.Sec) : n.Flat s x → n.Flat s y → x s = y s → ∀ᶠ t in 𝓝 s, x t = y t
  flat_basis : ∃ (k : ℕ) (x : Fin k → n.Sec),
    ∀ᶠ t in 𝓝 s,
      (∀ y, n.Flat t y ↔ ∃ c : Fin k → ℂ, ∀ᶠ u in 𝓝 t, y u = ∑ i, c i • x i u) ∧ ∃ b : Basis (Fin k) ℂ (n.H t), ∀ i, b i = x i t
  stays (x : n.Sec) : n.Flat s x → x s ∈ n.primC s → ∀ᶠ t in 𝓝 s, x t ∈ n.primC t
  frame : ∃ L : n.Row, n.QuotientFrame s L
  quartic (hd : n.d = 4) (k : ℕ) (w : Fin k → H2 (n.X s)) :
    LinearIndependent ℝ w → (∀ i, n.Primitive11 s (w i)) → n.IsTransverse s w

/-- Projection of primitive Betti cohomology to the Hodge quotient
has maximal real rank on each rational subspace. -/
def MaximalRank (s : n.Space) : Prop :=
  ∀ W : Submodule ℚ (H2 (n.X s)), W ≤ n.Vrat s →
    let image := (fun v => (filOne (n.X s)).mkQ (n.complexify s v)) '' (W : Set _)
    finrank ℝ (Submodule.span ℝ image) = min (finrank ℚ W) (2 * n.p)

def onOpen (D : MvPolynomial n.Index ℚ) : Set n.Space :=
  {s | MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun i => s i) D ≠ 0}

end Deg

/-- The period lemmas. We include the `Estimates` for this same Hilbert set. -/
def SurfaceRanks : Prop :=
  ∀ n : Deg,
    (∀ s, n.Good s → n.LocalFacts s) ∧
    ∃ D, (n.onOpen D).Nonempty ∧
      (∀ s ∈ n.onOpen D, n.Good s ∧
        ∃ w, w ≠ 0 ∧ n.IsTransverse s (fun _ : Unit => w)) ∧
      ∃ S, n.IsHilbert S ∧ S ⊆ n.onOpen D ∧
        ∀ s ∈ S, n.MaximalRank s ∧ n.Estimates s

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
