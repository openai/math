module

public import OAI.NumberTheory.Langlands.AutRealization
public import OAI.NumberTheory.Langlands.AutDefs

/-!
# Regular and cuspidal spectra

Interfaces:
* `HaveRegular` — model of automorphic L² with evaluation on smooth vectors
* `HaveCuspRealization` — realizations of unitary cuspidal representations
* `CuspDecay` — rapid decay seminorm bounds
* `HaveCuspDecomp` — discrete decomposition of cuspidal L²
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

/-- Compatibility of a map from automorphic L² to a Hilbert
representation with (compactly supported) averages of translates. -/
def MapsAutoIntegrals (π : HilbRep G) (T : (G → ℂ) → π) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {k : α → ℂ} {b : α → G} {s : Set G},
    Integrable k μ → Measurable b → IsCompact s →
    (∀ᵐ x ∂μ, k x ≠ 0 → b x ∈ s) →
    ∀ {f}, IsAutoL2 f →
    IsAutoL2 (fun g => ∫ x, k x * f (g * b x) ∂μ) ∧
    T (fun g => ∫ x, k x * f (g * b x) ∂μ) =
      ∫ x, k x • π.ρ (b x) (T f) ∂μ

/-- Isometric realization in cusp forms.
Used with an irreducible unitary π; the central character then ensures
the inner product integral is well-defined on the centered quotient. -/
structure CuspRealization (π : HilbRep G) extends AutoRealization π where
  cusp (v) : IsCuspidal (toAutoRealization.form v)
  memLp (v) : MemLp (toAutoRealization.form v) 2 (autoMeasure n F)
  inner (v w) : ⟪π.aVal v, π.aVal w⟫_ℂ =
    ∫ g, conj (toAutoRealization.form v g) * toAutoRealization.form w g ∂autoMeasure n F

lemma CuspRealization.form_injective {π : HilbRep G} (r : CuspRealization π) :
    Function.Injective r.form := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply π.aVal_injective
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), r.inner, hv]
  simp

/-- All unitary cuspidal representations admit a cuspidal automorphic
realization. Needed also when the split center acts nontrivially. -/
class HaveCuspRealization : Prop where
  realize_witness {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : UCusp F n) {f} (hf : IsAutoL2 f) (hc : IsCuspidal f) (v : π.rep.ASmooth)
    (hne : v ≠ 0)
    (he : ∀ g, l2Corr f g = ⟪π.rep.aVal v, π.rep.ρ g (π.rep.aVal v)⟫_ℂ) :
    ∃ r : CuspRealization π.rep, r.form v = f
  exists_realization {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : UCusp F n) : Nonempty (CuspRealization π.rep)

lemma UCusp.exists_realization [HaveCuspRealization] [NeZero n] (π : UCusp F n) :
    Nonempty (CuspRealization π.rep) :=
  HaveCuspRealization.exists_realization π

variable (n F)

/-- A model for the regular representation on L² of `AutoSpace`,
with point-evaluation on smooth vectors. -/
structure RegularData where
  rep : HilbRep G
  unitary : rep.Unitary
  split : rep.Split
  r : AutoRealization rep
  /-- Arbitrarily extended beyond continuous L². -/
  ofFn : (G → ℂ) →ₗ[ℂ] rep
  inner {f f'} (hf : IsAutoL2 f) (hf' : IsAutoL2 f') :
    ⟪ofFn f, ofFn f'⟫_ℂ = ∫ g, conj (f g) * f' g ∂autoMeasure n F
  ofFn_right {f} (hf : IsAutoL2 f) (g : G) :
    ofFn (fun x => f (x * g)) = rep.ρ g (ofFn f)
  maps_integrals : MapsAutoIntegrals rep ofFn
  isAutoL2 (v) : IsAutoL2 (r.form v)
  ofFn_form (v) : ofFn (r.form v) = rep.aVal v

class HaveRegular : Prop where
  exists_data (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] : Nonempty (RegularData n F)

/-- Decomposition of the centered cuspidal L² spectrum. -/
structure CuspDecomp where
  I : Type
  cusp : I → UCusp F n
  centered (i) : (cusp i).Centered
  r (i) : CuspRealization (cusp i).rep
  /-- Arbitrarily extended beyond continuous L². -/
  proj (i) : (G → ℂ) →ₗ[ℂ] (cusp i).rep
  proj_right (i) {f} (hf : IsAutoL2 f) (g : G) :
    proj i (fun x => f (x * g)) = (cusp i).rep.ρ g (proj i f)
  maps_integrals (i) : MapsAutoIntegrals (cusp i).rep (proj i)
  proj_adjoint (i) {f} (hf : IsAutoL2 f) (v : (cusp i).rep.ASmooth) :
    ⟪proj i f, (cusp i).rep.aVal v⟫_ℂ =
      ∫ g, conj (f g) * (r i).form v g ∂autoMeasure n F
  parseval {f f'} (hf : IsAutoL2 f) (hc : IsCuspidal f)
      (hf' : IsAutoL2 f') (hc' : IsCuspidal f') :
    HasSum (fun i => ⟪proj i f, proj i f'⟫_ℂ) (∫ g, conj (f g) * f' g ∂autoMeasure n F)
  proj_ne_zero {f} (hf : IsAutoL2 f) (hc : IsCuspidal f) (hne : f ≠ 0) :
    ∃ i, proj i f ≠ 0

class HaveCuspDecomp : Prop where
  exists_data (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] : Nonempty (CuspDecomp n F)

/-- Rapid decay estimates for cuspidal realizations at each level,
uniform in the smooth vector. Weights use quotient height after centering. -/
class CuspDecay : Prop where
  rapid {n : ℕ} {F : Type} [Field F] [NumberField F] [NeZero n]
    {π : HilbRep (MGL n (Adele F))} (r : AutoRealization π)
    (hu : π.Unitary) (hcusp : ∀ v, IsCuspidal (r.form v))
    (D : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ v ∈ π.aLevel m, ∀ g,
      ‖r.form v g‖ * qheight (centered g) ^ D ≤ C * π.aSemi d v

variable {n F}

lemma AutoRealization.cusp_bound [CuspDecay] [NeZero n] {π : HilbRep G}
    (r : AutoRealization π) (hu : π.Unitary)
    (hcusp : ∀ v, IsCuspidal (r.form v)) {m : ℕ} (hm : 0 < m) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ v ∈ π.aLevel m, ∀ g,
      ‖r.form v g‖ ≤ C * π.aSemi d v := by
  simpa only [pow_zero, mul_one] using CuspDecay.rapid r hu hcusp 0 hm

end OAI.NumberTheory.Langlands
