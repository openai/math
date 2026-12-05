module

public import OAI.Yamabe.Elliptic.LargeMassTransfer
import OAI.Yamabe.Elliptic.LargeMassFourier
import OAI.Yamabe.Sobolev.TorusSections
import OAI.Yamabe.Sobolev.TorusDerivatives
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import Mathlib.Topology.Compactness.LocallyFinite
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Elliptic.SobolevOperatorDef
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
## Putting the massive parametrix together

For a parameter-elliptic pair:

* Frozen coefficients on torus: apply `fourier_uniform`.
* General case near a point: zoom to torus. Uniform solvability of the frozen problem
  persists at small scales; via `transfer` obtain local solver.
* Global: combine local solvers with a partition of unity. The cutoff commutators
  drop order, so on local solutions they are o(1).
-/

noncomputable section
namespace Yamabe.Elliptic.LargeMass

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Manifolds Filter Topology TopologicalSpace

open Sobolev

variable {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section Torus
variable {ι : Type} [Fintype ι]
local notation "T" => UnitAddTorus ι
local notation "F" => (ι → ℝ)
local notation "P₀" => (1 : VectorBundle T V)
local notation "Q₀" => (1 : VectorBundle T W)

variable [DimensionLEFour (ι → ℝ)]

open scoped Real in
omit [DimensionLEFour (ι → ℝ)] in
private theorem norm_casFreq (n : ι → ℤ) : ‖n‖ ≤ ‖casFreq n‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have hp : 1 ≤ 2 * π := one_le_mul_of_one_le_of_one_le one_le_two
    (one_le_two.trans Real.two_le_pi)
  calc
    ‖n i‖ ≤ 2 * π * ‖n i‖ := le_mul_of_one_le_left (norm_nonneg _) hp
    _ = ‖casFreq n (Pi.single i 1)‖ := by
      rw [casFreq_single, norm_mul, Real.norm_of_nonneg (zero_le_one.trans hp), Int.norm_eq_abs]
      rfl
    _ ≤ ‖casFreq n‖ := by
      simpa only [Pi.norm_single, norm_one, mul_one] using
        (casFreq n).le_opNorm (Pi.single i 1)

/-- Fourier synthesis in global Sobolev. -/
private def synH (m : ℕ) [HighOrder m] : Modes ι V (m : ℝ) ≃L[ℝ] (P₀).SobolevSections m :=
  (torusCLE ι V m).symm

private theorem synH_single (m : ℕ) [HighOrder m] (n : ι → ℤ) (v : V) (z : T) :
    synH m (Modes.single n v) z = cas n z • v :=
  torusCLE_symm_single ..

variable {D : (UnitAddTorus ι → V) → UnitAddTorus ι → W}
    {σ : UnitAddTorus ι → ((ι → ℝ) →L[ℝ] ℝ) → V → W}
    {D' : (UnitAddTorus ι → W) → UnitAddTorus ι → V}
    {σ' : UnitAddTorus ι → ((ι → ℝ) →L[ℝ] ℝ) → W → V}

omit [FiniteDimensional ℝ V] [DimensionLEFour (ι → ℝ)] in
private theorem diff_mode (n : ι → ℤ) (v : V) (z : T) :
    diff (fun y => cas n y • v) z = cas (-n) z • (casFreq n).smulRight v := by
  have h := (firstOrder_diff (X := T) (V := V)).leibniz (smooth_cas n z) (u := fun _ => v)
    (Bundle.smoothSectionAt_one.mpr smoothAt_const)
  rw [diff_const, diff_cas, smul_zero, zero_add] at h
  refine h.trans (DFunLike.ext _ _ fun x => ?_)
  exact (smul_smul _ _ _).symm

/-- Action on a single Hartley mode. The first-order operator flips the frequency. -/
private theorem sobolev_mode (m : ℕ) [HighOrder m] (h : FirstOrder P₀ Q₀ D σ)
    (A : (F →L[ℝ] V) →L[ℝ] W) (he : ∀ u z, D u z = A (diff u z))
    (n : ι → ℤ) (v : V) :
    sobolevOperator m P₀ Q₀ D (synH (m+1) (Modes.single n v)) =
      synH m (Modes.single (-n) (principal A (casFreq n) v)) := by
  apply HilbertSections.ext
  intro z
  rw [h.sobolevOperator_apply Bundle.regular_one Bundle.regular_one, synH_single, he,
    funext (synH_single (m+1) n v), diff_mode, map_smul, principal_apply]

/-- The second-order composition acts diagonally; use the symbol bound. -/
private theorem frozen (m : ℕ) [HighOrder m] (h : FirstOrder P₀ Q₀ D σ) (h' : FirstOrder Q₀ P₀ D' σ')
    (A : (F →L[ℝ] V) →L[ℝ] W) (A' : (F →L[ℝ] W) →L[ℝ] V)
    (he : ∀ u z, D u z = A (diff u z)) (he' : ∀ u z, D' u z = A' (diff u z))
    (hs : ∀ (t : ℝ) η, 0 ≤ t → (0 < t ∨ η ≠ 0) →
      ∀ v, t • v = principal A' η (principal A η v) → v = 0) :
    Uniform ((P₀).lower _ _) (second m P₀ Q₀ D D') := by
  refine fourier_uniform (synH (ι := ι) (V := V) (m+2)) (synH m) (by push_cast; rfl)
    (principal A) (principal A') hs casFreq norm_casFreq _ _ ?_
  intro t n v
  rw [add_apply, smul_apply,
      second, ContinuousLinearMap.comp_apply,
      sobolev_mode (m+1) h A he, sobolev_mode m h' A' he', neg_neg, casFreq_neg, map_neg,
      neg_apply, sub_eq_add_neg, map_add, map_add, map_smul, map_smul]
  suffices (P₀).lower (m+2) m (synH (m+2) (Modes.single n v)) =
      synH m (Modes.single n v) by rw [this]
  exact HilbertSections.ext fun z => by rw [(P₀).lower_apply Bundle.regular_one (by omega), synH_single, synH_single]

end Torus

public section
sobModels X E
variable [CompactSpace X] [Boundaryless X]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
    {D : (X → V) → X → W} {D' : (X → W) → X → V}
    {σ : X → (E →L[ℝ] ℝ) → V → W} {σ' : X → (E →L[ℝ] ℝ) → W → V}

/-- From the frozen problem, via small perturbation and transfer. -/
private theorem local_solve (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ') (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0)
    (x : X) : LocalSolved (second m P Q D D') x := by
  let ι := Fin (Module.finrank ℝ E)
  have : DimensionLEFour (ι → ℝ) := ⟨by simpa [ι] using dimension_le_four E⟩
  let p : VectorBundle (UnitAddTorus ι) V := 1
  let q : VectorBundle (UnitAddTorus ι) W := 1
  obtain ⟨φ, hφ, h0⟩ := centered (Boundaryless.inside x)
  obtain ⟨A, d, τ, hA, hd, hd0, he, -⟩ := zoom h hP hQ hφ h0
  obtain ⟨A', d', τ', hA', hd', hd0', he', -⟩ := zoom h' hQ hP hφ h0
  let L (r : ℝ) := second m p q (d r) (d' r)
  have hL : Continuous L :=
    continuousOn_univ.mp <|
      (hd'.sobolevOperator_smooth (m := m) Bundle.regular_one Bundle.regular_one).continuousOn.clm_comp
        (hd.sobolevOperator_smooth (m := m+1) Bundle.regular_one Bundle.regular_one).continuousOn
  have hf : Uniform (p.lower _ _) (L 0) := by
    refine frozen m (hd.op trivial) (hd'.op trivial) A A' hd0 hd0' ?_
    intro t η ht hn v hv
    rw [hA, hA'] at hv
    exact hs _ _ _ _ ht (hn.imp_right (covector_nonzero hφ)) hv
  obtain ⟨r, hu, hr⟩ := (((hL.tendsto 0).eventually hf.stable).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0:ℝ))).exists
  change r ≠ 0 at hr
  exact transfer m h h' hP hQ (hd.op trivial) (hd'.op trivial) (zoomChart_la hφ hr)
    (inv_ne_zero hr) (he r hr) (he' r hr) hu

private def cut (m : ℕ) (P : VectorBundle X V) (f : X → ℝ) :
    P.SobolevSections m →L[ℝ] P.SobolevSections m :=
  P.mapSobolev P m (fun x => f x • ContinuousLinearMap.id ℝ V)

variable {f : X → ℝ}

include E

omit [Boundaryless X] in
private theorem cut_apply (m : ℕ) [HighOrder m] (hP : P.Regular ⊤) (hf : Smooth ⊤ f)
    (u : P.SobolevSections m) (x : X) :
    cut m P f u x = f x • u x :=
  P.mapSobolev_apply hP hP ((Bundle.smoothSection_clm_id.smul hf).sob (hP.hom hP)) u x

omit [Boundaryless X] in
/-- Commutator of a first-order operator with a cutoff is of order zero: factors
through `lower`. -/
private theorem comm (m : ℕ) [HighOrder m] (h : FirstOrder P Q D σ)
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hf : Smooth ⊤ f) :
    ∃ B : P.SobolevSections m →L[ℝ] Q.SobolevSections m, ∀ u : P.SobolevSections (m+1),
      sobolevOperator m P Q D (cut (m+1) P f u) =
        cut m Q f (sobolevOperator m P Q D u) + B (P.lower _ _ u) := by
  let g := fun x => symbolBilinear (σ x) (diff f x)
  have hg : (P.hom Q).SmoothSection ⊤ g := by
    have hdf := hf.smoothSection_diff (m := ⊤) le_top
    rw [tangentBundle_self, Bundle.pull_one] at hdf
    exact (h.symbolBilinear_smooth hP).clm_apply hdf
  refine ⟨P.mapSobolev Q m g, fun u => ?_⟩
  apply HilbertSections.ext
  intro x
  rw [HilbertSections.val_add, Pi.add_apply, cut_apply m hQ hf,
      P.mapSobolev_apply hP hQ (hg.sob (hP.hom hQ)), P.lower_apply hP (by omega),
      h.sobolevOperator_apply hP hQ, h.sobolevOperator_apply hP hQ]
  have he : (cut (m+1) P f u).val = f • u.val := funext (cut_apply (m+1) hP hf u)
  rw [he, h.leibniz ((hf x).of_le le_top) (u.property.smoothSection hP (high_one _) x)]
  rw [show g x (u x) = _ from h.symbolBilinear_apply x (diff f x) (u x)]

omit [Boundaryless X] in
/-- The commutator drops order. -/
private theorem comm_second (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ') (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hf : Smooth ⊤ f) :
    ∃ C : P.SobolevSections (m+1) →L[ℝ] P.SobolevSections m, ∀ u : P.SobolevSections (m+2),
      second m P Q D D' (cut (m+2) P f u) =
        cut m P f (second m P Q D D' u) + C (P.lower _ _ u) := by
  obtain ⟨B, hB⟩ := comm (m+1) h hP hQ hf
  obtain ⟨B', hB'⟩ := comm m h' hQ hP hf
  refine ⟨B'.comp (sobolevOperator m P Q D) + (sobolevOperator m Q P D').comp B, fun u => ?_⟩
  have he : Q.lower (m+1) m (sobolevOperator (m+1) P Q D u) =
      sobolevOperator m P Q D (P.lower _ _ u) := by
    apply HilbertSections.ext
    intro x
    rw [Q.lower_apply hQ (by omega), h.sobolevOperator_apply hP hQ, h.sobolevOperator_apply hP hQ,
        P.lower_val hP (by omega)]
  rw [second, ContinuousLinearMap.comp_apply, hB, map_add, hB', he, add_assoc]
  rfl

/-- Global solvability, by patching with cutoffs. -/
theorem patch (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ') (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0) :
    ∀ᶠ t : ℝ in atTop, Function.Surjective
      ⇑(t • P.lower (m+2) m + second m P Q D D') := by
  choose U hU hsolve using local_solve m h h' hP hQ hs
  obtain ⟨ρ, hρ, hsub⟩ := partitionOfUnity ⊤ U (fun x => ⟨x, hU x⟩)
  have fin := ρ.locallyFinite.finite_nonempty_of_compact
  have sum_one : ∑ x ∈ fin.toFinset, cut m P (ρ x) = 1 := by
    refine DFunLike.ext _ _ fun u => ?_
    apply HilbertSections.ext
    intro y
    have hs₁ : ∑ x ∈ fin.toFinset, ρ x y = 1 :=
      ρ.sum_finsupport' trivial (fun x hx =>
        fin.mem_toFinset.mpr ⟨y, (ρ.mem_finsupport y).mp hx⟩)
    rw [sum_apply]
    change HilbertSections.eval y (∑ x ∈ fin.toFinset, cut m P (ρ x) u) = u y
    rw [map_sum]
    change ∑ x ∈ fin.toFinset, cut m P (ρ x) u y = u y
    simp only [cut_apply m hP (hρ _), ← Finset.sum_smul, hs₁, one_smul]
  -- Thus to approximate the identity, it suffices to approximate each cutoff.
  apply Approx.surjective
  rw [← sum_one]
  refine Approx.sum _ _ fun x => ?_
  obtain ⟨C, hC⟩ := comm_second m h h' hP hQ (hρ x)
  refine (hsolve x).cutoff _ (cut (m+2) P (ρ x)) ?_ ?_ C hC
  · intro a b hab
    apply HilbertSections.ext
    intro y
    rw [cut_apply m hP (hρ x), cut_apply m hP (hρ x)]
    by_cases hy : ρ x y = 0
    · rw [hy, zero_smul, zero_smul]
    · rw [hab y (hsub x (subset_tsupport _ hy))]
  · intro u
    apply HilbertSections.ext
    intro y
    rw [P.lower_apply hP (by omega), cut_apply (m+2) hP (hρ x),
        cut_apply m hP (hρ x), P.lower_apply hP (by omega)]

end

end Yamabe.Elliptic.LargeMass

end
end OAI

namespace OAI

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Elliptic.LargeMass

open Manifolds Sobolev Filter Topology TopologicalSpace

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section

sobModels X E
variable [CompactSpace X] [Boundaryless X]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {D' : (X → W) → X → V}
  {σ : X → (E →L[ℝ] ℝ) → V → W} {σ' : X → (E →L[ℝ] ℝ) → W → V}

/-- On a closed manifold the parameter-elliptic pencil `t + D'D` is surjective
`H^{m+2} → H^m` for large positive `t`. -/
theorem main (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ') (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0) :
    ∀ᶠ t : ℝ in atTop, Function.Surjective
      ⇑(t • P.lower (m+2) m + (sobolevOperator m Q P D').comp (sobolevOperator (m+1) P Q D)) :=
  patch m h h' hP hQ hs

end

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Unparameterized X] [RegularModel X ⊤]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}

omit [FiniteDimensional ℝ W] in
/-- If D has injective symbol at an interior point, we can identify it near that point
with (a nonzero scalar times) an operator with injective symbol on a torus. -/
theorem transplant (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {x : X} (hx : Inside x) (hi : ∀ ξ, ξ ≠ 0 → Function.Injective (σ x ξ)) :
    let T := UnitAddTorus (Fin (Module.finrank ℝ E))
    ∃ (φ : X → T) (ψ : T → X) (c : ℝ), ∃ D' σ',
      LocalInverseAt ⊤ φ ψ x ∧ 0 < c ∧ FirstOrder (1 : VectorBundle T V) (1 : VectorBundle T W) D' σ' ∧
      (∀ z ξ, ξ ≠ 0 → Function.Injective (σ' z ξ)) ∧
      ∀ᶠ y in 𝓝 x, ∀ u : T → V, SmoothAt 1 u (φ y) →
        D (fun p ↦ P.frame x p (u (φ p))) y = Q.frame x y (c • D' u (φ y)) := by
  obtain ⟨φ, hφ, h0⟩ := centered hx
  obtain ⟨_, DT, τ, _, hT, _, he, hiT⟩ := zoom h hP hQ hφ h0
  obtain ⟨r, hr, hir⟩ : ∃ r > (0:ℝ), ∀ z ξ, ξ ≠ 0 → Function.Injective (τ r z ξ) :=
    (Eventually.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)
      ((hiT hi).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ψ, hψ⟩ := zoomChart_la hφ hr.ne'
  exact ⟨_, ψ, r⁻¹, DT r, τ r, hψ, inv_pos.mpr hr, hT.op trivial, hir, he r hr.ne'⟩

end Yamabe.Elliptic.LargeMass

end
end OAI

namespace OAI

/-!
# Large mass surjectivity

For a parameter-elliptic pencil `t + D'D` on a closed manifold we prove surjectivity
for large positive `t`, at high Sobolev regularity. This is the main parametrix input
for elliptic theory on closed bases in this project. We also export the
transplant-to-torus construction used in the proof, to allow reducing local interior
regularity to closed manifold results.

### Proof strategy

Use the parameter not just to invert the frozen symbol but to make all errors small
enough to get *exact* surjectivity. There are two parts:

1. For constant coefficients on a torus, invert by Fourier analysis. Localize this
   result at each point of our manifold by a rescaling trick. In this way we can
   solve locally, with a family of solution operators tending to zero in a slightly
   weaker norm as the mass goes to infinity.
2. Patch these local solution operators using a partition of unity. The cutoff
   errors tend to zero by the smallness just mentioned.

Here is more detail on (1):

* In a neighborhood of a point, use coordinates y and local frames of both bundles,
  with y = 0 at the point. D is then of the form

      D u(y) = A(y) du(y) + B(y) u(y),

  with A, B smooth near 0.
* Transplant D to an operator Dᵣ on the torus:

      Dᵣ u(z) = A(r Z(z)) du(z) + r B(r Z(z)) u(z).

  Here Z is a smooth function giving standard flat coordinates near zero; r is a
  small parameter about zero. For r ≠ 0, Dᵣ then corresponds to r D near zero,
  with y = r z. For r = 0, D₀ is the frozen operator. Importantly this family
  is smooth through r = 0, so the induced maps on Sobolev spaces depend
  continuously on r. Likewise D'ᵣ.
* t + D'₀D₀ acts diagonally on the real Fourier modes (Hartley, cos+sin).
  At frequency k it is given by t − σ'₀(2π k) σ₀(2π k). This has inverse
  bounded by C (1+|k|)⁻² uniformly for t ≥ 1 by parameter ellipticity.
  Hence we have right inverses between Sobolev levels m and m+2, uniformly
  bounded in t.
* The condition of having uniformly bounded right inverses for large t is open.
  Thus we can now fix a small r > 0 such that we have it also for t + D'ᵣDᵣ,
  or equivalently for t + r⁻² D'ᵣDᵣ. As t → ∞ these right inverses into level
  m+2 must even converge to zero if viewed as taking values in level m+1
  (by compact embedding).
* Using coordinate pullbacks and cutoffs, transfer to a local solver
  (operators on our manifold solving near the given point).

All of this works with abstract first-order operators; no metric, weak adjoint or
low Sobolev space is needed here. Further, mass surjectivity will suffice for
downstream mass bijectivity by applying also to the formal adjoint.
-/

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic

open Manifolds Sobolev Filter Topology TopologicalSpace

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section

sobModels X E
variable [CompactSpace X] [Boundaryless X]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {D' : (X → W) → X → V}
  {σ : X → (E →L[ℝ] ℝ) → V → W} {σ' : X → (E →L[ℝ] ℝ) → W → V}

/-- On a closed manifold the parameter-elliptic pencil `t + D'D` is surjective
`H^{m+2} → H^m` for large positive `t`. -/
public theorem mass_surjective (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ') (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hs : ∀ x ξ v (t : ℝ), 0 ≤ t → (0 < t ∨ ξ ≠ 0) →
      t • v = σ' x ξ (σ x ξ v) → v = 0) :
    ∀ᶠ t : ℝ in atTop, Function.Surjective
      ⇑(t • P.lower (m+2) m + (sobolevOperator m Q P D').comp (sobolevOperator (m+1) P Q D)) :=
  LargeMass.main m h h' hP hQ hs

end

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] [RegularModel X ⊤]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
  {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [FiniteDimensional ℝ W] in
/-- If D has injective symbol at an interior point, we can identify it near that point
with (a nonzero scalar times) an operator with injective symbol on a torus. -/
public theorem FirstOrder.transplant (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    {x : X} (hx : Inside x) (hi : ∀ ξ, ξ ≠ 0 → Function.Injective (σ x ξ)) :
    let T := UnitAddTorus (Fin (Module.finrank ℝ E))
    ∃ (φ : X → T) (ψ : T → X) (c : ℝ), ∃ D' σ',
      LocalInverseAt ⊤ φ ψ x ∧ 0 < c ∧ FirstOrder (1 : VectorBundle T V) (1 : VectorBundle T W) D' σ' ∧
      (∀ z ξ, ξ ≠ 0 → Function.Injective (σ' z ξ)) ∧
      ∀ᶠ y in 𝓝 x, ∀ u : T → V, SmoothAt 1 u (φ y) →
        D (fun p ↦ P.frame x p (u (φ p))) y = Q.frame x y (c • D' u (φ y)) :=
  LargeMass.transplant h hP hQ hx hi

end Yamabe.Elliptic

end OAI
