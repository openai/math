module

public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.RankHomScore
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Discrepancy correction terms

Across two wires we would like flags (or tilt references) on the
first wire to pair against cuts on the second as though independent.
The exact corrections are integrals (or sums) of discrepancies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac NNReal _root_.Topology
open MeasureTheory Filter

variable {C : Ac} [Tensor C] (W : WireSys C) {A B : C}

/-- Correction for tilt bonuses. -/
def tiltCorrection (p : W.pred A) (J : CutTilt (W.pred B)) : ℝ :=
  (J.map fun x => x.1 * W.discrepancy p x.2).sum

variable (p : W.pred A)

@[simp] theorem tiltCorrection_nil :
    W.tiltCorrection p (B := B) [] = 0 := by simp [tiltCorrection]

@[simp] theorem tiltCorrection_cons (x : ℝ≥0 × W.pred B) (J : CutTilt (W.pred B)) :
    W.tiltCorrection p (x :: J) = x.1 * W.discrepancy p x.2 + W.tiltCorrection p J := by
  simp [tiltCorrection]

theorem tiltCorrection_zero (J : CutTilt (W.pred B))
    (h : J.Uses (fun q => W.discrepancy p q = 0)) : W.tiltCorrection p J = 0 := by
  induction J with
  | nil => exact W.tiltCorrection_nil p
  | cons x J ih =>
    obtain ⟨hx, hJ⟩ := (CutTilt.uses_cons ..).mp h
    rw [W.tiltCorrection_cons, hx, mul_zero, zero_add]
    exact ih hJ

theorem rk_lcyl_inf_cyl (q : W.pred B) :
    rk (W.ten.lcyl B p ⊓ W.ten.cyl A q) = rk q * rk p + W.discrepancy p q := by
  rw [inf_comm, W.discrepancy_comm, discrepancy, add_sub_cancel]
  rfl

theorem bonus_lcyl (J : CutTilt (W.pred B)) :
    (J.refMap (W.ten.cyl A)).bonus (W.ten.lcyl B p) =
      J.bonus ⊤ * rk p + W.tiltCorrection p J := by
  induction J with
  | nil => simp
  | cons x J ih =>
    rw [CutTilt.refMap_cons, CutTilt.bonus_cons, CutTilt.bonus_cons, W.tiltCorrection_cons,
      ih, top_inf_eq]
    simp only [W.rk_lcyl_inf_cyl]
    ring

variable [W.Complete] {F : Score (W.pred B)}

/-- Correction for pairing. -/
def flagCorrection (F : Score (W.pred B)) : ℝ := ∫ t, W.discrepancy p (F.ge t)

private theorem layerCorrection (hf : F.L1) :
    Integrable (fun t => W.discrepancy p (F.ge t)) ∧
    ((W.rankCyl A).mapScore F).pair (.ind (W.ten.lcyl B p)) =
      F.mean * rk p + W.flagCorrection p F := by
  obtain ⟨hi, he⟩ := Score.mean_by_layer hf
  obtain ⟨hj, hj'⟩ := Score.pair_ind_by_layer
    (hf.mapScore (W.rankCyl A)) (W.ten.lcyl B p)
  have eq : (fun t => W.discrepancy p (F.ge t)) = fun t =>
      (rk (W.ten.lcyl B p ⊓ ((W.rankCyl A).mapScore F).ge t) -
        if t ≤ 0 then rk (W.ten.lcyl B p) else 0) -
      (rk (F.ge t) - if t ≤ 0 then rk (⊤ : W.pred B) else 0) * rk p := by
    funext t
    rw [RankHom.ge_mapScore, W.rankCyl_apply, W.rk_lcyl_inf_cyl, W.rk_lcyl, W.rk_top]
    split <;> ring
  rw [flagCorrection, eq]
  refine ⟨hj.sub (hi.mul_const _), ?_⟩
  rw [he, hj', integral_sub hj (hi.mul_const _), integral_mul_const, add_sub_cancel]

theorem integrable_discrepancy (hf : F.L1) :
    Integrable (fun t => W.discrepancy p (F.ge t)) :=
  (W.layerCorrection p hf).1

theorem pair_lcyl (hf : F.L1) :
    ((W.rankCyl A).mapScore F).pair (.ind (W.ten.lcyl B p)) =
      F.mean * rk p + W.flagCorrection p F :=
  (W.layerCorrection p hf).2

theorem flagCorrection_nonpos (h : ∀ t, W.discrepancy p (F.ge t) ≤ 0) :
    W.flagCorrection p F ≤ 0 := integral_nonpos h

private theorem zero_of_left {f : ℝ → ℝ} (hi : Integrable f)
    (hc : ∀ t, Tendsto f (𝓝[<] t) (𝓝 (f t)))
    (hn : ∀ t, f t ≤ 0) (he : (∫ t, f t) = 0) (t : ℝ) : f t = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun t => neg_nonneg.mpr (hn t))
    hi.neg).mp (by rw [integral_neg, he, neg_zero])
  apply (hn t).antisymm
  by_contra! ht
  obtain ⟨a, ha, h⟩ := (nhdsLT_basis t).mem_iff.mp ((hc t).eventually (gt_mem_nhds ht))
  have hpos : 0 < volume (Set.Ioo a t) := by simp [ha]
  refine hpos.ne' (measure_mono_null ?_ (ae_iff.mp hae))
  intro x hx hz
  exact (show f x < 0 from h hx).ne (neg_eq_zero.mp hz)

theorem discrepancy_zero_of_correction (hf : F.L1)
    (h : ∀ t, W.discrepancy p (F.ge t) ≤ 0) (he : 0 ≤ W.flagCorrection p F)
    (t : ℝ) : W.discrepancy p (F.ge t) = 0 :=
  zero_of_left (W.integrable_discrepancy p hf)
    (fun s => ((W.continuous_discrepancy p).tendsto _).comp (F.tendsto_ge_left s))
    h ((W.flagCorrection_nonpos p h).antisymm he) t

/-- If a positive width times the discrepancy is bounded pointwise,
the correction has the same bound for a flag in that width. -/
theorem flagCorrection_le (hf : F.L1) {a w c : ℝ} (hw : 0 < w)
    (hr : F.InRange a (a + w)) (h : ∀ t, w * W.discrepancy p (F.ge t) ≤ c) :
    W.flagCorrection p F ≤ c := by
  calc
    _ ≤ ∫ t, (Set.Ioc a (a+w)).indicator (fun _ => c / w) t := by
      refine integral_mono (W.integrable_discrepancy p hf)
        ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))) ?_
      intro t
      dsimp only
      rcases le_or_gt t a with ht | ht
      · rw [Set.indicator_of_notMem (fun h => ht.not_gt h.1)]
        have lo := hr.1 t
        rw [Score.ge_constant, ite_eq_left ht] at lo
        rw [top_unique lo, W.discrepancy_top]
      rcases le_or_gt t (a+w) with ht' | ht'
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, ht'⟩), le_div_iff₀' hw]
        exact h t
      · rw [Set.indicator_of_notMem (fun h => ht'.not_ge h.2)]
        have hi := hr.2 t
        rw [Score.ge_constant, ite_eq_right ht'.not_ge] at hi
        rw [bot_unique hi, W.discrepancy_bot]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,
        Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hw.le,
        mul_div_cancel₀ _ hw.ne']

end OAI.NumberTheory.Langlands.WireSys
