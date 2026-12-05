module

public import OAI.Yamabe.Elliptic.GlobalRegularity
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Sobolev.MixedAlgebra
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Elliptic.LargeMass
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

namespace Yamabe.Elliptic.Fredholm

open Yamabe Yamabe.Manifolds Yamabe.Sobolev
open Function Filter Topology

sobModels X E
sobModels Y F

variable
  {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}

def LocalSobolev (m : ℕ) (u : X → V) (x : X) : Prop :=
  MixedRegularity ⊤ m (fun (_ : ℝ) => u) 0 x

include E

section

variable {m : ℕ} [HighOrder m] {x : X} {u v : X → V}

omit [FiniteDimensional ℝ V] E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HighOrder m] in
lemma LocalSobolev.congr (hu : LocalSobolev m u x) (h : u =ᶠ[𝓝 x] v) : LocalSobolev m v x :=
  MixedRegularity.congr hu ((continuous_snd.tendsto ((0:ℝ), x)).eventually h.symm)

omit [FiniteDimensional ℝ V] E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HighOrder m] in
lemma LocalSobolev.eventually (hu : LocalSobolev m u x) : ∀ᶠ y in 𝓝 x, LocalSobolev m u y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (MixedRegularity.eventually hu)

omit [FiniteDimensional ℝ V] in
lemma LocalSobolev.sa1 (hu : LocalSobolev m u x) : SmoothAt 1 u x :=
  MixedRegularityWithin.right (r := 1) hu (by have := high_order m; omega)

omit [FiniteDimensional ℝ V] in
lemma loc_of_sa (hu : SmoothAt ⊤ u x) : LocalSobolev m u x :=
  MixedRegularityWithin.space (hu.of_le le_top)

omit [FiniteDimensional ℝ V] in
lemma LocalSobolev.add (hu : LocalSobolev m u x) (hv : LocalSobolev m v x) : LocalSobolev m
    (u + v) x :=
  MixedRegularityWithin.add hu hv

omit [FiniteDimensional ℝ V] in
lemma LocalSobolev.smul (hu : LocalSobolev m u x) {r : X → ℝ} (hr : SmoothAt ⊤ r x) :
    LocalSobolev m (r • u) x :=
  MixedRegularityWithin.smul (loc_of_sa hr) hu

omit [FiniteDimensional ℝ V] in
lemma loc_zero : LocalSobolev m (0 : X → V) x := loc_of_sa smoothAt_const

omit [FiniteDimensional ℝ W] in
lemma LocalSobolev.symb (hu : LocalSobolev m u x) (hD : FirstOrder 1 1 D σ) {r : X → ℝ}
    (hr : Smooth ⊤ r) :
    LocalSobolev m (fun y => σ y (diff r y) (u y)) x := by
  have hdr := (hr x).smoothSectionAt_diff (m := ⊤) le_top
  rw [tangentBundle_self ℝ] at hdr
  have hv := Bundle.SmoothSectionAt.clm_apply (hD.symbolBilinear_smooth Bundle.regular_one x) hdr
  have hA : SmoothAt ⊤ (fun y => symbolBilinear (σ y) (diff r y)) x := hv
  simp_rw [← hD.symbolBilinear_apply]
  exact MixedRegularityWithin.clm_apply (loc_of_sa hA) hu

include F

omit [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] in
lemma LocalSobolev.pull {φ : X → Y} {ψ : Y → X} {v : Y → V}
    (hv : LocalSobolev m v (φ x)) (h : LocalInverseAt ⊤ φ ψ x) :
    LocalSobolev m (fun y => v (φ y)) x :=
  MixedRegularityWithin.pull hv h.smoothAt (h.of_le le_top).diff_bijective.surjective

omit [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [Unparameterized Y] in
lemma LocalSobolev.pull' (hu : LocalSobolev m u x) {φ : X → Y} {ψ : Y → X}
    (h : LocalInverseAt ⊤ φ ψ x) :
    LocalSobolev m (fun z => u (ψ z)) (φ x) :=
  LocalSobolev.pull (by rwa [h.left.self_of_nhds]) h.symm

end

section

variable (hD : FirstOrder 1 1 D σ)
include hD

omit [FiniteDimensional ℝ W] in
lemma LocalSobolev.cutoff {m : ℕ} [HighOrder m] {u : X → V} {r : X → ℝ}
    (hr : Smooth ⊤ r)
    (hs : tsupport r ⊆ {y | LocalSobolev m u y ∧ LocalSobolev m (D u) y})
    (y : X) : LocalSobolev m (r • u) y ∧ LocalSobolev m (D (r • u)) y := by
  by_cases hy : y ∈ tsupport r
  · obtain ⟨hu, hdu⟩ := hs hy
    refine ⟨hu.smul (hr y), ?_⟩
    apply ((hdu.smul (hr y)).add (hu.symb hD hr)).congr
    filter_upwards [hu.eventually] with z hz
    exact (hD.leibniz ((hr z).of_le le_top) (show SmoothAt 1 u z from hz.sa1)).symm
  · have he : (0 : X → V) =ᶠ[𝓝 y] r • u := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change 0 = r z • u z
      rw [show r z = 0 from hz, zero_smul]
    refine ⟨loc_zero.congr he, loc_zero.congr ?_⟩
    filter_upwards [he.eventuallyEq_nhds] with z hz
    exact (hD.zero z).symm.trans (hD.congr Bundle.smoothSectionAt_zero hz)

lemma regularity_triv [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Boundaryless X]
    (hinj : ∀ x ξ, ξ ≠ 0 → Injective (σ x ξ))
    {m : ℕ} [HighOrder m] {u : X → V} {x : X}
    (hu : LocalSobolev (m+1) u x) (hdu : LocalSobolev (m+1) (D u) x) :
    LocalSobolev (m+2) u x := by
  obtain ⟨r, hr, hs, h1, _⟩ := HasSmoothBumps.bump (n := ⊤)
    (s := {y | LocalSobolev (m+1) u y ∧ LocalSobolev (m+1) (D u) y}) (hu.eventually.and hdu.eventually)
  have h := LocalSobolev.cutoff hD hr hs
  have hsm : (1 : VectorBundle X V).SmoothSection 1 (r • u) := fun y => (h y).1.sa1
  have hd : (1 : VectorBundle X W).SobolevSection (m+1) (D (r • u)) :=
    sob_iff.mpr fun y => (h y).2
  have hreg := regularity hD Bundle.regular_one Bundle.regular_one hinj hsm hd
  apply LocalSobolev.congr (sob_iff.mp hreg x)
  filter_upwards [h1] with y hy
  change r y • u y = u y
  rw [show r y = 1 from hy, one_smul]

end

section

variable (hD : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
include hD hP hQ

include F in
omit hQ in
lemma via_triv [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [Boundaryless Y]
    {x : X} {φ : X → Y} {ψ : Y → X} {c : ℝ}
    {D' : (Y → V) → Y → W} {σ' : Y → (F →L[ℝ] ℝ) → V → W}
    (hinv : LocalInverseAt ⊤ φ ψ x) (hc : 0 < c) (hD' : FirstOrder 1 1 D' σ')
    (hi : ∀ y ξ, ξ ≠ 0 → Injective (σ' y ξ))
    (ht : ∀ᶠ y in 𝓝 x, ∀ u : Y → V, SmoothAt 1 u (φ y) →
      D (fun p => P.frame x p (u (φ p))) y = Q.frame x y (c • D' u (φ y)))
    {m : ℕ} [HighOrder m] {u : X → V} :
    P.MixedSection ⊤ (m+1) (fun (_ : ℝ) => u) 0 x →
    Q.MixedSection ⊤ (m+1) (fun (_ : ℝ) => D u) 0 x →
    P.MixedSection ⊤ (m+2) (fun (_ : ℝ) => u) 0 x := by
  let f y := (P.frame x y).symm (u y)
  let g y := (Q.frame x y).symm (D u y)
  change LocalSobolev (m+1) f x → LocalSobolev (m+1) g x → LocalSobolev (m+2) f x
  intro hf hg
  let v z := f (ψ z)
  have hv : LocalSobolev (m+1) v (φ x) := hf.pull' hinv
  have hev : (fun y => v (φ y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hinv.left] with y hy using congrArg f hy
  have he : u =ᶠ[𝓝 x] (fun y => P.frame x y (v (φ y))) := by
    filter_upwards [hev] with y hy
    rw [hy]
    exact ((P.frame x y).apply_symm_apply _).symm
  have hu1 : P.SmoothSectionAt 1 u x := hf.sa1
  have he' : ∀ᶠ y in 𝓝 x, g y = c • D' v (φ y) := by
    filter_upwards [ht, hu1.eventually ((hP x).of_le le_top), he.eventuallyEq_nhds,
      hinv.smoothAt.continuousAt.eventually hv.eventually] with y ht hu he hv
    unfold g
    rw [hD.congr hu he, ht _ hv.sa1, ContinuousLinearEquiv.symm_apply_apply]
  have hd : LocalSobolev (m+1) (D' v) (φ x) := by
    apply ((hg.pull' hinv).smul (r := fun _ => c⁻¹) smoothAt_const).congr
    have hψ : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by
      simpa only [hinv.left.self_of_nhds] using hinv.inv_smoothAt.continuousAt.tendsto
    filter_upwards [hψ.eventually he', hinv.right] with z hz hφψ
    change c⁻¹ • g (ψ z) = D' v z
    rw [hz, hφψ, inv_smul_smul₀ hc.ne']
  exact ((regularity_triv hD' hi hv hd).pull hinv).congr hev

public theorem regularity_local [MeasurableSpace X] [BorelSpace X] {x : X} (hx : Inside x)
    (hinj : ∀ ξ, ξ ≠ 0 → Injective (σ x ξ))
    {m : ℕ} [HighOrder m] {u : X → V} :
    P.MixedSection ⊤ (m+1) (fun (_ : ℝ) => u) 0 x →
    Q.MixedSection ⊤ (m+1) (fun (_ : ℝ) => D u) 0 x →
    P.MixedSection ⊤ (m+2) (fun (_ : ℝ) => u) 0 x := by
  obtain ⟨φ, ψ, c, D', σ', hinv, hc, hD', hi, ht⟩ :=
    hD.transplant hP hQ hx hinj
  have := (⟨dimension_le_four E⟩ : DimensionLEFour.IsSmall (Module.finrank ℝ E))
  exact via_triv hD hP hinv hc hD' hi ht

end

end Yamabe.Elliptic.Fredholm

end OAI
