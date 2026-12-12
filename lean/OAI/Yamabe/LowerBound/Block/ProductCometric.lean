module

public import OAI.Yamabe.LowerBound.Block.AdaptedCharts
public import OAI.Yamabe.LowerBound.StretchingConditions
import OAI.Yamabe.LowerBound.Block.ChartStability
import OAI.Yamabe.MetricCollapse.Pullback
import OAI.Yamabe.MetricCollapse.LocalDecomposition
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Blend angular collapse terms on the two pants factors and cut them off near the edge of the
collar.
-/

namespace OAI

noncomputable section
namespace Yamabe.LowerBound.Block

open Set Filter Topology Manifolds Surgery MetricCollapse BlockPoint
open Pants (boundary cuffL)
open scoped Yamabe.NormedInstances

local notation "B" => Pants × Pants

def ramp (l u t : ℝ) : ℝ :=
  Real.smoothTransition ((t - l) / (u - l))

def activeFactor (b : Bool) : B → Pants :=
  cond b Prod.fst Prod.snd

def interiorWeight (d : ℝ) (b : Bool) : B → ℝ :=
  ramp (d / 8) d ∘ boundary ∘ activeFactor b

def singleFactorFamily (g : FamilyField Pants) (b : Bool) : FamilyField B :=
  cond b (g.cross g.freeze) (g.freeze.cross g)

def interpolatedFamily (d : ℝ) (g : FamilyField Pants) (b : Bool) : FamilyField B :=
  (g.cross g).rescale (interiorWeight d b) + (singleFactorFamily g b).rescale (fun y => 1 - interiorWeight d b y)

def collarCutoff (ε : ℝ) (y : B) : ℝ :=
  ramp (-ε) 0 (boundary y.1) * ramp (-ε) 0 (boundary y.2)

def blockFamily (d : ℝ) (g : FamilyField Pants) (ε : ℝ) : FamilyField BlockPoint :=
  fun z => (interpolatedFamily d g z.block).rescale (X := B) (collarCutoff ε) z.coordinates

/-! ## Cutoffs -/

variable {ρ d ε : ℝ} {g : FamilyField Pants}

theorem ramp_nonneg (l u t : ℝ) : 0 ≤ ramp l u t :=
  Real.smoothTransition.nonneg _

theorem ramp_low {l u t : ℝ} (h : l < u) (ht : t ≤ l) : ramp l u t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))

theorem ramp_high {l u t : ℝ} (h : l < u) (ht : u ≤ t) : ramp l u t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (by gcongr))

theorem smooth_ramp {l u : ℝ} (h : l < u) (hu : u < Klein.width) :
    Smooth ⊤ (ramp l u ∘ boundary) := by
  have sr : Smooth ⊤ (ramp l u) :=
    Smooth.of_contDiff (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  intro x
  rcases lt_or_ge (boundary x) Klein.width with hx | hx
  · obtain ⟨i, hi⟩ := Pants.boundary_exists_band x hx
    have hs := (Pants.cuff_invLocalDiffeomorphismAt i (Pants.inverseCollar_width i x hi)).inv_smoothAt
    rw [Pants.cuff_inverseCollar i x hi] at hs
    refine sr.comp_smoothAt (hs.fst.congr_of_eventuallyEq ?_)
    filter_upwards [(Pants.isOpen_band i).mem_nhds hi] with y hy
    exact (Pants.boundary_band i y hy).trans (Pants.inverseCollar_fst i y hy).symm
  · refine (smoothAt_const (y := 1)).congr_of_eventuallyEq ?_
    filter_upwards [Pants.continuous_boundary.continuousAt.eventually
      (eventually_gt_nhds (hu.trans_le hx))] with y hy using ramp_high h hy.le

theorem sm_activeFactor (b : Bool) : Smooth ⊤ (activeFactor b) := by
  cases b
  · exact smooth_snd
  · exact smooth_fst

theorem collarCutoff_core (hε : 0 < ε) {z : BlockPoint} (hz : z ∈ core) :
    collarCutoff ε z.coordinates = 1 := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (depth_nonneg.mpr hz)
  rw [collarCutoff, ramp_high (neg_neg_of_pos hε) h₁, ramp_high (neg_neg_of_pos hε) h₂, mul_one]

theorem interiorWeight_high (hd : 0 < d) (b : Bool) {y : B} (hy : d ≤ boundary (activeFactor b y)) :
    interiorWeight d b y = 1 :=
  ramp_high (by linarith) hy

/-! ## Pointwise -/

theorem product_eval_zero (h : StretchedFamily ρ d g) (y : B) (N : ℕ) :
    g.cross g y N 0 = 0 := by
  simp [FamilyField.cross, CometricFamily.cross, h.eval_zero, Cometric.cross]

theorem singleFactorFamily_zero (h : StretchedFamily ρ d g) (b : Bool) (y : B) (N : ℕ) :
    singleFactorFamily g b y N 0 = 0 := by
  cases b <;> simp [singleFactorFamily, FamilyField.cross, FamilyField.freeze, CometricFamily.cross, CometricFamily.freeze,
    h.eval_zero, Cometric.cross]

theorem blockFamily_eval (d : ℝ) (g : FamilyField Pants) (ε : ℝ) (z : BlockPoint) (N : ℕ) (t : ℝ) :
    blockFamily d g ε z N t =
      g.cross g z.coordinates N (t * collarCutoff ε z.coordinates * interiorWeight d z.block z.coordinates) +
      singleFactorFamily g z.block z.coordinates N (t * collarCutoff ε z.coordinates * (1 - interiorWeight d z.block z.coordinates)) :=
  rfl

theorem blockFamily_off (h : StretchedFamily ρ d g) (hε : 0 < ε) (z : BlockPoint)
    (hz : z ∉ thickenedCore ε) : blockFamily d g ε z = 0 := by
  have ht : collarCutoff ε z.coordinates = 0 := by
    rcases min_lt_iff.mp (show depth z < -ε from not_le.mp hz) with y | y
    · rw [collarCutoff, ramp_low (neg_neg_of_pos hε) y.le, zero_mul]
    · rw [collarCutoff, ramp_low (neg_neg_of_pos hε) y.le, mul_zero]
  funext N t
  simp [blockFamily_eval, ht, product_eval_zero h, singleFactorFamily_zero h]

theorem blockFamily_initiallyPositive (h : StretchedFamily ρ d g) (hε : 0 < ε) (z : BlockPoint)
    (hz : z ∈ core) : InitiallyPositive (blockFamily d g ε z) := by
  -- At N = 0 both recipes are precisely the full product. The two fades
  -- recombine to the same product by linear dependence on t.
  have same (b : Bool) : singleFactorFamily g b z.coordinates 0 = g.cross g z.coordinates 0 := by cases b <;> rfl
  have scale (t : ℝ) : g.cross g z.coordinates 0 t = t • g.cross g z.coordinates 0 1 := by
    dsimp only [FamilyField.cross, CometricFamily.cross, Cometric.cross]
    rw [h.initial_scaling _ t, h.initial_scaling _ t, Cometric.push_smul, Cometric.push_smul, smul_add]
  simp only [InitiallyPositive, blockFamily_eval, collarCutoff_core hε hz, same, one_mul]
  rw [scale (interiorWeight d z.block z.coordinates), scale (1 - interiorWeight d z.block z.coordinates),
    ← add_smul, add_sub_cancel, one_smul]
  exact (h.initiallyPositive z.coordinates.1).cross (h.initiallyPositive z.coordinates.2)

theorem blockFamily_blockInterior (h : StretchedFamily ρ d g) (hε : 0 < ε) (z : BlockPoint)
    (hz : d < depth z) : blockFamily d g ε z = g.cross g z.coordinates := by
  have hc := depth_nonneg.mp (h.δ_pos.trans hz).le
  have ht (b : Bool) : interiorWeight d b z.coordinates = 1 := by
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp hz.le
    apply interiorWeight_high h.δ_pos
    cases b
    · exact h₂
    · exact h₁
  funext N t
  simp [blockFamily_eval, collarCutoff_core hε hc, ht, singleFactorFamily_zero h]

/-! ## AdaptedFactor charts -/

local notation "R" => ℝ × ℝ

section

variable {V : Submodule ℝ R} {p : Prop} {f : R → Pants} {x : R}

theorem bdry_cuffL (i : Fin 3) (hx : |x.1| < Klein.width) : boundary (cuffL i x) = x.1 :=
  Pants.boundary_cuff i hx

theorem AdaptedFactor.constantAlong (hf : AdaptedFactor ρ d p V f x) :
    ConstantAlong V (boundary ∘ f) x := by
  cases hf with
  | collar i hx _ =>
    have hu : ∀ᶠ y : R in 𝓝 x, |y.1| < Klein.width :=
      continuous_fst.abs.continuousAt.eventually (eventually_lt_nhds hx)
    filter_upwards [continuousAt_fst.eventually hu, continuousAt_snd.eventually hu]
      with z h₁ h₂ hz
    rw [Function.comp_apply, Function.comp_apply, bdry_cuffL i h₂, bdry_cuffL i h₁]
    exact sub_eq_zero.mp (mem_angularSubspace.mp hz)
  | chart => exact .bot

theorem AdaptedFactor.localDecomposition (hf : AdaptedFactor ρ d p V f x)
    (h : StretchedFamily ρ d g) (hp : ¬ p) :
    LocalDecomposition V (g.pull f) x (boundary (f x) ≤ d) := by
  cases hf with
  | collar i hx hr =>
    rw [bdry_cuffL i hx]
    exact (h.collapse_on_cuff i (abs_lt.mp hx).1 hr).mono (by intro; linarith [h.δ_pos])
  | chart hf hx =>
    have hy := hx.resolve_right hp
    exact (h.decomposition_interior hf hy).mono (by intro; linarith [h.δ_pos])

theorem AdaptedFactor.localDecomposition_freeze (hf : AdaptedFactor ρ d p V f x)
    (h : StretchedFamily ρ d g) :
    LocalDecomposition V (g.freeze.pull f) x False := by
  cases hf with
  | collar i hx hr =>
    exact (h.collapse_on_cuff i (abs_lt.mp hx).1 hr).freeze le_rfl
  | chart hf => exact h.decomposition_frozen hf

end

/-! ## Products of factor charts -/

section

variable {V W : Submodule ℝ R} {f k : R → Pants} {b : Bool} {x : R × R}
  (hf : AdaptedFactor ρ d (b = false ∧ boundary (k x.2) < d / 8) V f x.1)
  (hk : AdaptedFactor ρ d (b = true ∧ boundary (f x.1) < d / 8) W k x.2)
include hf hk

local notation "plot" => Prod.map f k
local notation "levelX" => boundary (activeFactor b (plot x))
local notation "shallow" => depth (BlockPoint.mk b (plot x)) ≤ d

theorem cross_localDecomposition {g₁ g₂ : FamilyField Pants} {p q : Prop}
    (t₁ : LocalDecomposition V (g₁.pull f) x.1 p) (t₂ : LocalDecomposition W (g₂.pull k) x.2 q) :
    LocalDecomposition (V.prod W) ((g₁.cross g₂).pull plot) x (p ∨ q) :=
  (t₁.cross t₂).congr (FamilyField.pull_cross_eventually g₁ g₂ hf.localDiffeomorphismAt hk.localDiffeomorphismAt)

theorem singleFactorFamily_rescale_localDecomposition (h : StretchedFamily ρ d g)
    (hs : SmoothAt ⊤ (interiorWeight d b ∘ plot) x) (hv : ConstantAlong (V.prod W) (interiorWeight d b ∘ plot) x) :
    LocalDecomposition (V.prod W) (((singleFactorFamily g b).rescale (fun y => 1 - interiorWeight d b y)).pull plot) x
      (interiorWeight d b (plot x) < 1) := by
  have solo_tame : LocalDecomposition (V.prod W) ((singleFactorFamily g b).pull plot) x (levelX ≤ d) := by
    cases b
    · exact (cross_localDecomposition hf hk (hf.localDecomposition_freeze h) (hk.localDecomposition h (by simp))).mono Or.inr
    · exact (cross_localDecomposition hf hk (hf.localDecomposition h (by simp)) (hk.localDecomposition_freeze h)).mono Or.inl
  rw [FamilyField.pull_rescale]
  refine (solo_tame.rescale (smoothAt_const.sub hs) (hv.postcomp (1 - ·)) ?_).mono ?_
  · exact .of_forall (fun _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
  · intro ha
    exact ⟨le_of_not_gt (fun hy => ha.ne (interiorWeight_high h.δ_pos b hy.le)), sub_pos.mpr ha⟩

theorem full_rescale_localDecomposition (h : StretchedFamily ρ d g)
    (hs : SmoothAt ⊤ (interiorWeight d b ∘ plot) x) (hv : ConstantAlong (V.prod W) (interiorWeight d b ∘ plot) x) :
    LocalDecomposition (V.prod W) (((g.cross g).rescale (interiorWeight d b)).pull plot) x
      (shallow ∧ 0 < interiorWeight d b (plot x)) := by
  by_cases hx : levelX < d / 8
  · -- The product family may fail to admit a local decomposition before weighting, but contributes nothing here.
    have hc : ContinuousAt (boundary ∘ activeFactor b ∘ plot) x :=
      Pants.continuous_boundary.continuousAt.comp
        ((sm_activeFactor b).comp_smoothAt (hf.localDiffeomorphismAt.prodMap hk.localDiffeomorphismAt).smoothAt).continuousAt
    have hz : ∀ᶠ y in 𝓝 x, interiorWeight d b (plot y) = 0 := by
      filter_upwards [hc.eventually (eventually_lt_nhds hx)] with y hy
      exact ramp_low (by linarith [h.δ_pos]) hy.le
    refine LocalDecomposition.zero.transfer ?_ (fun ha => ha.2.ne' hz.self_of_nhds)
    filter_upwards [hz] with y hy
    have : (g.cross g).rescale (interiorWeight d b) (plot y) = 0 := by
      funext N t
      simp [FamilyField.rescale, CometricFamily.rescale, hy, product_eval_zero h]
    simp [FamilyField.pull, this]
  · have ht : LocalDecomposition (V.prod W) ((g.cross g).pull plot) x shallow :=
      (cross_localDecomposition hf hk
        (hf.localDecomposition h (by rintro ⟨rfl, hy⟩; exact hx hy))
        (hk.localDecomposition h (by rintro ⟨rfl, hy⟩; exact hx hy))).mono min_le_iff.mp
    exact ht.rescale hs hv (.of_forall (fun _ => ramp_nonneg ..))

theorem interpolatedFamily_localDecomposition (h : StretchedFamily ρ d g) :
    LocalDecomposition (V.prod W) ((interpolatedFamily d g b).pull plot) x shallow := by
  have hs : SmoothAt ⊤ (interiorWeight d b ∘ plot) x := by
    have su : Smooth ⊤ (ramp (d / 8) d ∘ boundary) :=
      smooth_ramp (by linarith [h.δ_pos]) (by linarith [h.δ_pos, h.δ_lt, h.ρ_lt])
    exact (su.comp (sm_activeFactor b)).comp_smoothAt (hf.localDiffeomorphismAt.prodMap hk.localDiffeomorphismAt).smoothAt
  have hv : ConstantAlong (V.prod W) (interiorWeight d b ∘ plot) x := by
    cases b
    · exact hk.constantAlong.snd.postcomp (ramp _ _)
    · exact hf.constantAlong.fst.postcomp (ramp _ _)
  unfold interpolatedFamily
  rw [FamilyField.pull_add]
  refine ((full_rescale_localDecomposition hf hk h hs hv).add (singleFactorFamily_rescale_localDecomposition hf hk h hs hv)).mono ?_
  intro low
  rcases lt_or_ge 0 (interiorWeight d b (plot x)) with ha | ha
  · exact .inl ⟨low, ha⟩
  · exact .inr (ha.trans_lt zero_lt_one)

theorem collarCutoff_localDecomposition (h : StretchedFamily ρ d g) (hε : 0 < ε) :
    LocalDecomposition (V.prod W) (((interpolatedFamily d g b).rescale (collarCutoff ε)).pull plot) x
      (BlockPoint.mk b (plot x) ∈ core ∧ shallow) := by
  have hs : SmoothAt ⊤ (collarCutoff ε ∘ plot) x := by
    have r := smooth_ramp (neg_neg_of_pos hε) Klein.width_pos
    exact ((r.comp smooth_fst).mul (r.comp smooth_snd)).comp_smoothAt (hf.localDiffeomorphismAt.prodMap hk.localDiffeomorphismAt).smoothAt
  have hv : ConstantAlong (V.prod W) (collarCutoff ε ∘ plot) x :=
    (hf.constantAlong.fst.pair hk.constantAlong.snd).postcomp
      (fun p => ramp (-ε) 0 p.1 * ramp (-ε) 0 p.2)
  refine ((interpolatedFamily_localDecomposition hf hk h).rescale hs hv (.of_forall fun _ =>
    mul_nonneg (ramp_nonneg ..) (ramp_nonneg ..))).mono ?_
  rintro ⟨hz, low⟩
  exact ⟨low, zero_lt_one.trans_eq (collarCutoff_core hε hz).symm⟩

end

/-! ## Conclusion -/

theorem blockFamily_pull (d : ℝ) (g : FamilyField Pants) (ε : ℝ) (b : Bool) :
    (blockFamily d g ε).pull (BlockPoint.mk b) = (interpolatedFamily d g b).rescale (collarCutoff ε) := by
  funext y
  rw [FamilyField.pull, diff_mk]
  exact CometricFamily.pull_id ((interpolatedFamily d g b).rescale (collarCutoff ε) y)

/-- Make the raw contribution of each block, exact on the deep part. -/
public theorem exists_blockFamily (h : StretchedFamily ρ d g) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, BlockFamily ρ d s ε ∧ ∀ x : BlockPoint, d < depth x → s x = g.cross g x.coordinates := by
  refine ⟨blockFamily d g ε, ⟨blockFamily_off h hε, blockFamily_initiallyPositive h hε, ?_⟩, blockFamily_blockInterior h hε⟩
  intro V p x hp
  induction hp with
  | prod b hf hk =>
    have ht := collarCutoff_localDecomposition hf hk h hε
    rw [← blockFamily_pull] at ht
    exact ht.congr (FamilyField.pull_comp_eventually _ (localDiffeomorphismAt_mk ..) (hf.localDiffeomorphismAt.prodMap hk.localDiffeomorphismAt))
  | comp hp hh ih =>
    exact (ih.pull hh).congr (FamilyField.pull_comp_eventually _ hp.localDiffeomorphismAt hh.localDiffeomorphismAt)

end Yamabe.LowerBound.Block

end

end OAI
