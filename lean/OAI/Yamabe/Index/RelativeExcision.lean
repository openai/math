module

public import OAI.Yamabe.Index.InsertionData
public import OAI.Yamabe.Dirac.CliffordIndexDef
import OAI.Yamabe.Index.BlockIndex
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Relative index excision

A block reflection interchanges two clutching insertions inside flat coordinate patches. Its
inverse also intertwines the principal symbols. Thus inserting a charge changes the index by the
same amount on both manifolds.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section
open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Index
open Manifolds Monopole

venue X E4
venue Y E4
variable [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y]
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ClutchingInsertion

variable (p : ClutchingInsertion X) (q : ClutchingInsertion Y)

/-! ## The angle

On both patches use the same angle t: π/2 at the core (reflection exchanges
the patches) to zero outside a compact set of the common flat region.
-/

structure IsCutoff (t : E4 → ℝ) : Prop where
  smooth : Smooth ⊤ t
  core : t =ᶠ[𝓝 0] fun _ => Real.pi / 2
  compact : IsCompact (tsupport t)
  flat : tsupport t ⊆ {z | ∀ v,
    p.θ (p.e z) (diff p.e z v) = SpinGaugeGroup.rotRep (p.f (p.e z)) v}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] in
theorem exists_common_cutoff : ∃ t : E4 → ℝ, p.IsCutoff t ∧ q.IsCutoff t := by
  obtain ⟨s, ⟨hs0, hs⟩, hs'⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem p.flat_near_center q.flat_near_center)
  obtain ⟨b, hb, hbs, hb0, -⟩ := HasSmoothBumps.bump (n := ⊤) hs0
  let t z := b z * (Real.pi / 2)
  have h : Smooth ⊤ t := hb.mul smooth_const
  have h0 : t =ᶠ[𝓝 0] fun _ => Real.pi / 2 :=
    hb0.mono fun z hz => by simp only [t, hz, one_mul]
  have ht : tsupport t ⊆ s := tsupport_mul_subset_left.trans hbs
  have hc := hs.of_isClosed_subset (isClosed_tsupport t) ht
  exact ⟨t, ⟨h, h0, hc, fun _ hz => (hs' (ht hz)).1⟩, h, h0, hc, fun _ hz => (hs' (ht hz)).2⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem chart_range_mem_nhds (z : E4) : range p.e ∈ 𝓝 (p.e z) :=
  (p.chart_inverse z).right.mono fun _ hz => ⟨_, hz⟩

def angle (t : E4 → ℝ) : X → ℝ :=
  (range p.e).indicator (t ∘ p.e')

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem angle_apply_chart (t : E4 → ℝ) (z : E4) : p.angle t (p.e z) = t z := by
  rw [angle, indicator_of_mem (mem_range_self z), Function.comp_apply, (p.chart_inverse z).eq]

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem angle_eventually (t : E4 → ℝ) (z : E4) :
    p.angle t =ᶠ[𝓝 (p.e z)] t ∘ p.e' :=
  (eventually_mem_set.mpr (p.chart_range_mem_nhds z)).mono fun _ hz => indicator_of_mem hz _

variable {p} {t : E4 → ℝ}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem IsCutoff.angle_eq_near_center (hp : p.IsCutoff t) :
    p.angle t =ᶠ[𝓝 (p.e 0)] fun _ => Real.pi / 2 :=
  (p.angle_eventually t 0).trans (hp.core.comp_tendsto (p.chart_inverse 0).inv_tendsto)

omit [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem IsCutoff.angle_zero_off_support (hp : p.IsCutoff t) {x : X} (hx : x ∉ p.e '' tsupport t) :
    p.angle t =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous p.e := continuous_iff_continuousAt.mpr fun z =>
    (p.chart_inverse z).smoothAt.continuousAt
  filter_upwards [(hp.compact.image hc).isClosed.isOpen_compl.mem_nhds hx] with y hy
  by_cases h : y ∈ range p.e
  · obtain ⟨z, rfl⟩ := h
    rw [angle_apply_chart]
    exact image_eq_zero_of_notMem_tsupport (fun hz => hy ⟨z, hz, rfl⟩)
  · exact indicator_of_notMem h _

omit [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem IsCutoff.smoothAt_angle (hp : p.IsCutoff t) (x : X) : SmoothAt ⊤ (p.angle t) x := by
  by_cases hx : x ∈ p.e '' tsupport t
  · obtain ⟨z, -, rfl⟩ := hx
    exact ((hp.smooth _).comp (p.chart_inverse z).inv_smoothAt).congr_of_eventuallyEq (p.angle_eventually t z)
  · exact smoothAt_const.congr_of_eventuallyEq (hp.angle_zero_off_support hx)

/-! ## The blocks

Each entry of the reflection matrix acts on sections as weighted pullback,
using the representation to match up fibers. Record conditions on such
actions before applying the representation.
-/

-- First X = receiving, second Y = source.
structure Entry (A B : Type) where
  baseMap : A → B
  gauge : A → SpinGaugeGroup
  coefficient : A → ℝ

variable (p) (t) (k : Fin 3 → ℤ)

def Entry.Compatible (j i : Fin 3 → ℤ) (d : Entry X Y) : Prop :=
  ∀ x, d.coefficient =ᶠ[𝓝 x] (fun _ => 0) ∨
    LocalDiffeomorphismAt ⊤ d.baseMap x ∧
    ((q.B i).pull d.baseMap).SmoothBundleMapAt (p.B j) ⊤ d.gauge x ∧
    SmoothAt ⊤ d.coefficient x ∧
    ∀ v, p.θ x v = SpinGaugeGroup.rotRep (d.gauge x) (q.θ (d.baseMap x) (diff d.baseMap x v))

-- `b = true` goes from charge k to charge zero; `!b` goes the other way.
def chargeAt (b : Bool) : Fin 3 → ℤ := if b then k else 0

def transitionGauge (b : Bool) (x : X) : SpinGaugeGroup := if b then p.g k x else (p.g k x)⁻¹

def diagonal (b : Bool) (a : ℝ) : Entry X X where
  baseMap := id
  gauge := p.transitionGauge k b
  coefficient x := a * Real.cos (p.angle t x)

def identifyPatches : X → Y := q.e ∘ p.e'

def frameChange (x : X) : SpinGaugeGroup := p.f x * (q.f (p.identifyPatches q x))⁻¹

def offDiagonal : Entry X Y where
  baseMap := p.identifyPatches q
  gauge := p.frameChange q
  coefficient x := Real.sin (p.angle t x)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] in
theorem identifyPatches_apply_chart (z : E4) : p.identifyPatches q (p.e z) = q.e z :=
  congrArg q.e (p.chart_inverse z).eq

variable {p q t}

omit [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] in
theorem IsCutoff.diagonal_compatible (hp : p.IsCutoff t) (b : Bool) (a : ℝ) :
    (p.diagonal t k b a).Compatible p p (chargeAt k (!b)) (chargeAt k b) := by
  unfold Entry.Compatible
  simp only [diagonal]
  intro x
  by_cases hx : x = p.e 0
  · subst x
    exact .inl (hp.angle_eq_near_center.mono fun y hy => by simp [hy])
  have hu := (p.gauge k).smoothBundleMapOn.smoothBundleMapAt (isOpen_compl_singleton.mem_nhds hx)
  refine .inr ⟨.id, ?_, smoothAt_const.mul ((hp.smoothAt_angle x).post_cd _ Real.contDiff_cos), ?_⟩
  · cases b
    · exact hu.inv
    · exact hu
  · have h : SpinGaugeGroup.rot (p.transitionGauge k b x) = 1 := by
      cases b <;> simp [transitionGauge, (p.gauge k).rotationBundle _ hx]
    intro v
    change _ = SO4.gl (SpinGaugeGroup.rot (p.transitionGauge k b x)) _
    rw [h, map_one, diff_id]
    rfl

omit [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [CompactSpace Y] [Boundaryless Y] in
omit [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] in
theorem IsCutoff.offDiagonal_compatible (hp : p.IsCutoff t) (hq : q.IsCutoff t) (j i : Fin 3 → ℤ) :
    (p.offDiagonal q t).Compatible p q j i := by
  unfold Entry.Compatible
  simp only [offDiagonal]
  intro x
  by_cases hx : x ∈ p.e '' tsupport t
  · obtain ⟨z, hz, rfl⟩ := hx
    have hs : LocalDiffeomorphismAt ⊤ (p.identifyPatches q) (p.e z) := (q.chart_inverse _).localDiffeomorphismAt.comp (p.chart_inverse z).symm.localDiffeomorphismAt
    refine .inr ⟨hs, ?_, (hp.smoothAt_angle _).post_cd _ Real.contDiff_sin, ?_⟩
    · have hh : (q.B i).SmoothFrameAt ⊤ q.f (p.identifyPatches q (p.e z)) := (q.frame i).smoothFrameAt (q.chart_range_mem_nhds _)
      exact ((p.frame j).smoothFrameAt (p.chart_range_mem_nhds z)).mul_inv (hh.pull hs.smoothAt)
    · intro v
      have ha := (p.chart_inverse z).of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
      obtain ⟨w, rfl⟩ := ha.diff_bijective.2 v
      rw [hp.flat hz w, frameChange, identifyPatches_apply_chart, identifyPatches,
        diff_comp ((q.chart_inverse _).smoothAt.of_le le_top) ha.inv_smoothAt, ha.eq,
        ContinuousLinearMap.comp_apply, ha.diff_left, hq.flat hz w, map_mul, map_inv]
      exact (congrArg (SpinGaugeGroup.rotRep _) (ContinuousLinearEquiv.symm_apply_apply _ _)).symm
  · exact .inl ((hp.angle_zero_off_support hx).mono fun y hy => by simp [hy])

/-! ## Inverse identities

On the first row we take cosine with positive sign, on the second
with negative sign (hence a reflection, rather than a rotation).
Both sine blocks exchange sections in patch frames, while the cosine
blocks apply gauges shifting charge. Compatibility on the overlap
comes from using the same clutch.
-/

variable (p q)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] in
theorem transition_on_overlap (b : Bool) {z : E4} (hz : z ≠ 0) :
    p.transitionGauge k b (p.e z) * p.frameChange q (p.e z) =
      p.frameChange q (p.e z) * q.transitionGauge k b (q.e z) := by
  rw [frameChange, identifyPatches_apply_chart,
      transitionGauge, transitionGauge,
      show p.g k (p.e z) = _ from eq_mul_inv_iff_mul_eq.mpr (p.transition k hz),
      show q.g k (q.e z) = _ from eq_mul_inv_iff_mul_eq.mpr (q.transition k hz)]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> group

/-- One row acts on a pair of raw sections. -/
def row (t : E4 → ℝ) (k : Fin 3 → ℤ) (ρ : SpinGaugeGroup →G (E ≃L[ℝ] E))
    (b : Bool) (a : ℝ) (u : X → E) (v : Y → E) (x : X) : E :=
  (a * Real.cos (p.angle t x)) • ρ (p.transitionGauge k b x) (u x) +
  Real.sin (p.angle t x) • ρ (p.frameChange q x) (v (p.identifyPatches q x))

theorem action_pair (ρ : SpinGaugeGroup →G (E ≃L[ℝ] E)) (g h : SpinGaugeGroup) (u : E) :
    ρ g (ρ h u) = ρ (g * h) u := by rw [map_mul]; rfl

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] in
theorem reflectionRow_comp (ρ : SpinGaugeGroup →G (E ≃L[ℝ] E)) (hp : p.IsCutoff t)
    (b : Bool) (a c : ℝ) (ha : a ^ 2 = 1) (hc : c = -a)
    (u : X → E) (v : Y → E) :
    p.row q t k ρ b a (p.row q t k ρ (!b) a u v) (q.row p t k ρ b c v u) = u := by
  subst c
  funext x
  have cancel : p.transitionGauge k b x * p.transitionGauge k (!b) x = 1 := by cases b <;> simp [transitionGauge]
  by_cases hx : x ∈ range p.e
  · obtain ⟨z, rfl⟩ := hx
    have cancel' : p.frameChange q (p.e z) * q.frameChange p (q.e z) = 1 := by
      simp only [frameChange, identifyPatches_apply_chart]
      group
    simp only [row, identifyPatches_apply_chart, angle_apply_chart, map_add, map_smul, action_pair,
      cancel, cancel', map_one, show ∀ x, (1 : E ≃L[ℝ] E) x = x from fun _ => rfl]
    by_cases hz : z = 0
    · subst z
      simp [hp.core.eq_of_nhds]
    rw [transition_on_overlap p q k b hz]
    calc
      _ = (a ^ 2 * Real.cos (t z) ^ 2 + Real.sin (t z) ^ 2) • u (p.e z) := by module
      _ = _ := by rw [ha, one_mul, Real.cos_sq_add_sin_sq, one_smul]
  · rw [row, angle, indicator_of_notMem hx, Real.cos_zero, Real.sin_zero,
      zero_smul, add_zero, row, angle, indicator_of_notMem hx, Real.cos_zero, Real.sin_zero,
      zero_smul, add_zero, mul_one, map_smul, action_pair, cancel, map_one, smul_smul,
      ← pow_two, ha, one_smul]; rfl

def reflectSections (t : E4 → ℝ) (k : Fin 3 → ℤ) (ρ : SpinGaugeGroup →G (E ≃L[ℝ] E)) (b : Bool)
    (u : (X → E) × (Y → E)) : (X → E) × (Y → E) :=
  (p.row q t k ρ b 1 u.1 u.2, q.row p t k ρ (!b) (-1) u.2 u.1)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] in
theorem IsCutoff.inverse (ρ : SpinGaugeGroup →G (E ≃L[ℝ] E)) (hp : p.IsCutoff t)
    (hq : q.IsCutoff t) (b : Bool) :
    Function.LeftInverse (p.reflectSections q t k ρ b) (p.reflectSections q t k ρ (!b)) := by
  rintro ⟨u, v⟩
  unfold reflectSections
  rw [Bool.not_not]
  refine Prod.ext (reflectionRow_comp p q k ρ hp b 1 (-1) (by simp) rfl u v) ?_
  simpa only [Bool.not_not] using reflectionRow_comp q p k ρ hq (!b) (-1) 1 (by simp) (by simp) v u

/-! ## Passing to symbols and indices -/

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] in
theorem symbol_equivariance (r : SymbolData E F)
    (x : X) (y : Y) (g : SpinGaugeGroup) (A : E4 →L[ℝ] E4)
    (h : ∀ v, p.θ x v = SpinGaugeGroup.rotRep g (q.θ y (A v)))
    (a : ℝ) (ξ : E4 →L[ℝ] ℝ) (u : E) :
    r.principalSymbol p.θ x (ξ ∘L A) (a • r.ρ g u) =
      a • r.τ g (r.principalSymbol q.θ y ξ u) := by
  have hR : IsGramIso (Gram.std E4) (Gram.std E4) (SpinGaugeGroup.rotRep g).toContinuousLinearMap :=
    ⟨ContinuousLinearMap.isInvertible_equiv, r.sym.orth g⟩
  have he (w) : A ((p.θ x).inverse (SpinGaugeGroup.rotRep g w)) = (q.θ y).inverse w := by
    apply (q.solder.isInvertible y).injective
    apply (SpinGaugeGroup.rotRep g).injective
    rw [← h, (p.solder.isInvertible x).self_apply_inverse,
      (q.solder.isInvertible y).self_apply_inverse]
  unfold Dirac.CliffordAction.principalSymbol Dirac.principalSymbol
  rw [map_smul, hR.sharp_natural (.std E4) (l := ξ ∘L (q.θ y).inverse)
      (m := (ξ ∘L A) ∘L (p.θ x).inverse) (fun w =>
      congrArg ξ (he w))]
  exact congrArg (a • ·) (r.sym.equiv g _ _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open Excision

def symbol (r : SymbolData E F) : BundledSymbol X E F where
  P := (p.B k).push r.ρ
  Q := (p.B k).push r.τ
  σ := r.principalSymbol p.θ
  elliptic := r.ellSym (p.regular k) (p.rotationBundle_eq k ▸ p.solder)

def Entry.map (d : Entry X Y) (r : SymbolData E F) : SymbolMap Y X E F where
  baseMap := d.baseMap
  left x := d.coefficient x • (r.ρ (d.gauge x)).toContinuousLinearMap
  right x := d.coefficient x • (r.τ (d.gauge x)).toContinuousLinearMap

variable {p q} (r : SymbolData E F)

omit [FiniteDimensional ℝ F] in
omit [BorelSpace X] [BorelSpace Y] [Boundaryless X] [Boundaryless Y] in
theorem Entry.Compatible.valid {j i : Fin 3 → ℤ} {d : Entry X Y} (h : d.Compatible p q j i) :
    (d.map r).Valid (q.symbol i r) (p.symbol j r) := by
  intro x
  rcases h x with h | ⟨hs, hg, hc, hθ⟩
  · left
    constructor <;> exact h.mono fun y hy => by simp [Entry.map, hy]
  · exact .inr ⟨hs.smoothAt, (hs.of_le le_top).diff_bijective.2,
      (hg.push r.ρ).smoothSectionAt.smul hc, (hg.push r.τ).smoothSectionAt.smul hc,
      p.symbol_equivariance q r _ _ _ _ hθ _⟩

variable (p q t)

def reflection (b : Bool) : Block X Y E F where
  xx := (p.diagonal t k b 1).map r
  xy := (p.offDiagonal q t).map r
  yx := (q.offDiagonal p t).map r
  yy := (q.diagonal t k (!b) (-1)).map r

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem reflection_domain (b : Bool) :
    (p.reflection q t k r b).left = p.reflectSections q t k r.ρ b := by
  funext u
  exact Prod.ext rfl (add_comm _ _)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompactSpace X] [Boundaryless X] [CompactSpace Y] [Boundaryless Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem reflection_codomain (b : Bool) :
    (p.reflection q t k r b).right = p.reflectSections q t k r.τ b := by
  funext u
  exact Prod.ext rfl (add_comm _ _)

variable {p q t}

omit [FiniteDimensional ℝ F] in
omit [BorelSpace X] [BorelSpace Y] [Boundaryless X] [Boundaryless Y] in
theorem IsCutoff.valid (hp : p.IsCutoff t) (hq : q.IsCutoff t) (b : Bool) :
    (p.reflection q t k r b).Valid
      (p.symbol (chargeAt k b) r) (q.symbol (chargeAt k (!b)) r)
      (p.symbol (chargeAt k (!b)) r) (q.symbol (chargeAt k b) r) where
  xx := (hp.diagonal_compatible k b 1).valid r
  xy := (hp.offDiagonal_compatible hq _ _).valid r
  yx := (hq.offDiagonal_compatible hp _ _).valid r
  yy := by simpa only [reflection, Bool.not_not] using (hq.diagonal_compatible k (!b) (-1)).valid r

end ClutchingInsertion

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [BorelSpace X] [BorelSpace Y] in
/-- Inserting clutch charge changes the index by a universal amount. -/
public theorem excision (p : ClutchingInsertion X) (q : ClutchingInsertion Y)
    (r : SymbolData E F) (k : Fin 3 → ℤ) :
    r.index (p.B k) p.θ - r.index (p.B 0) p.θ =
      r.index (q.B k) q.θ - r.index (q.B 0) q.θ := by
  obtain ⟨t, hp, hq⟩ := p.exists_common_cutoff q
  rw [sub_eq_sub_iff_add_eq_add, add_comm (r.index (q.B k) q.θ)]
  refine Excision.index_total_eq (hp.valid k r hq true) (hp.valid k r hq false) ?_ ?_ ?_ ?_ <;>
    simp only [ClutchingInsertion.reflection_domain, ClutchingInsertion.reflection_codomain] <;>
    exact ClutchingInsertion.IsCutoff.inverse p q k _ hp hq _

end Yamabe.Index

end

end OAI
