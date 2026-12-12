module

public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Index.SymbolCharges
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Index.GaugeIndex
import OAI.Yamabe.Index.DiagonalTwist
import OAI.Yamabe.Index.ClutchingInsertion
import OAI.Yamabe.Index.StandardSphereSolder
import OAI.Yamabe.Index.RelativeExcision
import OAI.Yamabe.Index.UntwistedASD
import OAI.Yamabe.Index.UntwistedSpinor
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.RoundSphere.RoundExistence

/-!
# Transferring the charge dependence of the index

Relative excision identifies the linear parts of the full and circle-fixed indices with those on
the standard sphere. The zero-charge estimates bound their constant terms.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.Index

open Manifolds Monopole RoundSphere Clutching Fredholm Gauge
open scoped Yamabe.NormedInstances

venue X E4
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

open Dirac ChargeFormula
variable {θ : Solder X E4}

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open ContinuousLinearMap in
omit [MeasurableSpace X] [BorelSpace X] in
/-- Interpolate symbolically via a blend of the inverse solders. Use that
pulling a nonzero covector across a blend is like pulling some nonzero
covector across the initial inverse. -/
private theorem index_eq_of_flattening (r : SymbolData E F) {θ' : Solder X E4}
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hθ' : B.rotationBundle.SmoothSolder ⊤ θ')
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ((1 - t) • (θ x).inverse + t • (θ' x).inverse).IsInvertible) :
    r.index B θ = r.index B θ' := by
  have he := r.ellSym hB hθ
  apply he.symbolIndex_line (r.ellSym hB hθ')
  intro t ht x ξ hξ
  let a := (1 - t) • (θ x).inverse + t • (θ' x).inverse
  let η := ξ ∘L a ∘L θ x
  have hiθ := (hθ x).2.self_of_nhdsWithin (Set.mem_insert ..)
  have hn : η ≠ 0 := by
    intro hz
    apply hξ
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := ((hi t ht x).comp hiθ).surjective v
    exact DFunLike.congr_fun hz w
  have e : η ∘L (θ x).inverse = ξ ∘L a := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (ξ ∘L a) (hiθ.self_apply_inverse v)
  suffices (fun v => (1 - t) • r.principalSymbol θ x ξ v + t • r.principalSymbol θ' x ξ v) = r.principalSymbol θ x η from
    this.symm ▸ he.bij x η hn
  funext v
  simp only [CliffordAction.principalSymbol, principalSymbol, e, a, comp_add, comp_smul, map_add, map_smul,
    add_apply, smul_apply]

end

/-- Use the flattening deformation, then
classification of bundles by charge. -/
private theorem index_difference_eq_standard (ht : TopologicalSphere X)
    {P : Bundle X SO4} (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) :
    ∃ p : ClutchingInsertion X, ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P →
      ∀ k, charge θ.orient B.adjointGaugeBundle = ofTriple k →
      fullSymbol.index B θ = fullSymbol.index (p.B k) p.θ ∧
      fixedSymbol.index B θ = fixedSymbol.index (p.B k) p.θ := by
  obtain ⟨p, rfl, ho, hi⟩ := exists_clutchingInsertion ht hP hθ
  refine ⟨p, ?_⟩
  intro B hB hrot k hk
  obtain ⟨u, hu⟩ := (ht.classify _ hθ.orient B hB).2
    (p.B k) (p.regular k) ((p.rotationBundle_eq k).trans hrot.symm) (by rw [hk, ← ho, p.charge])
  have hθ₀ : B.rotationBundle.SmoothSolder ⊤ θ := hrot ▸ hθ
  have hθ₁ : B.rotationBundle.SmoothSolder ⊤ p.θ := hrot ▸ p.solder
  have hθ₂ : (p.B k).rotationBundle.SmoothSolder ⊤ p.θ := p.rotationBundle_eq k ▸ p.solder
  rw [index_eq_of_flattening fullSymbol hB hθ₀ hθ₁ hi, index_eq_of_flattening fixedSymbol hB hθ₀ hθ₁ hi]
  exact ⟨fullSymbol.index_eq_of_iso hB (p.regular k) hθ₁ hθ₂ hu.1 hu.2,
    fixedSymbol.index_eq_of_iso hB (p.regular k) hθ₁ hθ₂ hu.1 hu.2⟩

omit [BorelSpace X] in
/-- Transfer slopes from the earlier calculation for the smooth sphere.
ClutchingInsertion both X and the standard sphere, then excision identifies the
index difference (k versus zero). -/
private theorem index_of_insertion (p : ClutchingInsertion X) (k : Fin 3 → ℤ) :
    (fullSymbol.index (p.B k) p.θ : ℝ) =
      fullSymbol.index (p.B 0) p.θ + fullSlope (ofTriple k) ∧
    (fixedSymbol.index (p.B k) p.θ : ℝ) =
      fixedSymbol.index (p.B 0) p.θ + fixedSlope (ofTriple k) := by
  obtain ⟨Y, hc, hf, hy, P, θ', hP, hθ⟩ := exists_standardSphere_solderForm
  have ht : TopologicalSphere Y := hy.elim fun e _ => ⟨e⟩
  obtain ⟨sp, -⟩ := hy.roundGeometry hP hθ
  obtain ⟨s, tr⟩ := index_difference_eq_standard ht hP sp.smoothSolder
  have h (j) := tr _ (sp.canonical_good j) (sp.canonical_rot j) j (charge_canonicalBundle sp j)
  constructor
  · rw [add_comm, ← sub_eq_iff_eq_add, ← Int.cast_sub, excision p s,
      Int.cast_sub, ← (h k).1, ← (h 0).1, (formula sp k).1, (formula sp 0).1]
    simp [fullSlope]
  · rw [add_comm, ← sub_eq_iff_eq_add, ← Int.cast_sub, excision p s,
      Int.cast_sub, ← (h k).2, ← (h 0).2, (formula sp k).2, (formula sp 0).2]
    simp [fixedSlope]

/-- The offsets at charge zero obey a bound. Indeed, two copies of the matter
block have the index of five trilinear blocks, and we only need that the
ASD block has nonpositive index. Here the gauge bundle is trivial. -/
private theorem fixed_offset_bound (ht : TopologicalSphere X) (p : ClutchingInsertion X) :
    5 * fixedSymbol.index (p.B 0) p.θ ≤ 2 * fullSymbol.index (p.B 0) p.θ := by
  have hs : (p.B 0).rotationBundle.SmoothSolder ⊤ p.θ := p.rotationBundle_eq 0 ▸ p.solder
  obtain ⟨S, hS, he⟩ := p.zero_charge_bundle
  rw [fixedSymbol, asdSymbol.index_prod trilinearSymbol (p.regular 0) hs,
    fullSymbol, asdSymbol.index_prod spinorCliffordPair (p.regular 0) hs]
  have ha : (p.B 0).adjointGaugeBundle = 1 := by
    rw [he]
    apply Bundle.ext
    funext x y
    exact SpinGaugeGroup.adj_spin (S.frame x y)
  have := ht.simplyConnected
  have h₁ := untwistedASD_index_nonpos (p.regular 0) ha hs
  rw [he] at hs h₁ ⊢
  have h₂ := untwisted_trilinear_index hS hs
  omega

/-- Hence for fixed solder, both indices are affine in the charge;
their intercepts d and f satisfy `5 f ≤ 2 d`. -/
private theorem index_affine_in_charge (ht : TopologicalSphere X)
    {P : Bundle X SO4} (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) :
    ∃ d f : ℝ, 5 * f ≤ 2 * d ∧
      ∀ (B : Bundle X SpinGaugeGroup), B.Regular ⊤ → B.rotationBundle = P →
        let k := charge θ.orient B.adjointGaugeBundle
        (fullSymbol.index B θ : ℝ) = d + fullSlope k ∧
        (fixedSymbol.index B θ : ℝ) = f + fixedSlope k := by
  obtain ⟨p, tr⟩ := index_difference_eq_standard ht hP hθ
  refine ⟨fullSymbol.index (p.B 0) p.θ, fixedSymbol.index (p.B 0) p.θ,
    by exact_mod_cast fixed_offset_bound ht p, ?_⟩
  intro B hB hrot
  obtain ⟨k, hk⟩ := chargeLattice_iff.mp (ht.classify _ hθ.orient B hB).1
  obtain ⟨d, f⟩ := tr B hB hrot k hk
  rw [hk, d, f]
  exact index_of_insertion p k

/-- Calibrate d on the split structure: `d = -a`, with a the full slope
evaluated at split charge. We have `a = 10` in the application. -/
public theorem index_formula_of_splitCharge (ht : TopologicalSphere X) (hB : B.Regular ⊤)
    (hq : q.RegularBackground B.rotationBundle) :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    let a := fullSlope (charge q.solderForm.orient (B.rotationBundle.push SpinGaugeGroup.split).adjointGaugeBundle)
    (monopoleIndex q B : ℝ) = -a + fullSlope k ∧
      (fixedSymbol.index B q.solderForm : ℝ) ≤ -(2 / 5) * a + fixedSlope k := by
  have hP : B.rotationBundle.Regular ⊤ := hB.push SpinGaugeGroup.rot
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun _ => hq.solder _ (Set.mem_univ _)
  obtain ⟨d, f, h, hidx⟩ := index_affine_in_charge ht hP hθ
  obtain ⟨dB, fB⟩ := hidx B hB rfl
  -- anchor
  let C := B.rotationBundle.push SpinGaugeGroup.split
  have hr : C.rotationBundle = B.rotationBundle := by
    apply Bundle.ext
    funext x y
    exact SpinGaugeGroup.rot_split _
  have hC : C.Regular ⊤ := hP.push SpinGaugeGroup.split
  have hq' : q.RegularBackground C.rotationBundle := by rw [hr]; exact hq
  have e := (hidx C hC hr).1
  rw [← index_bridge hC hq', index_twist hP hq, Int.cast_zero] at e
  rw [index_bridge hB hq, dB, fB]
  dsimp only
  constructor
  · linear_combination -e
  · linear_combination (1 / 5) * h - (2 / 5) * e

end Yamabe.Index

end OAI
