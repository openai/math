module

public import OAI.NumberTheory.ShaAV.MX.Eval.Gauss
public import OAI.NumberTheory.ShaAV.MX.Eval.Budget
public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# A boundedness condition for arcs

We control the affine coordinates at indices of max-norm residual
coordinate. These indices normalize the coordinates to be at most
one in absolute value at the center. The condition gives a radius
on which this holds throughout, up to a factor 2 in the archimedean
case. The condition does *not* control the normalized projective
coordinates (`coord`) which can have poles on the disc.
-/

public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC

/-- A constant large enough to cover various geometric costs
(by fixed powers). -/
structure Enough (X : AV) (w : World) (K : ℝ) : Prop where
  base : baseSlack X w ≤ K
  dup (i) : w.loss (X.dup i).support.card ≤ K
  add (i j) : w.loss (X.addPoly i j).support.card ≤ K

lemma enough_exists (X : AV) : ∃ s : Slack, ∀ w, Enough X w (s w) := by
  obtain ⟨d,hd⟩ := Slack.uniform fun i => Slack.arch (X.dup i).support.card
  obtain ⟨a,ha⟩ := Slack.uniform fun p : X.ι × X.ι =>
    Slack.arch (X.addPoly p.1 p.2).support.card
  refine ⟨baseSlack X ⊔ d ⊔ a, fun w => ?_⟩
  rw [Slack.sup_apply, Slack.sup_apply]
  exact ⟨(le_max_left ..).trans (le_max_left ..),
    fun i => le_max_of_le_left (le_max_of_le_right ((Slack.loss_le_arch ..).trans (hd i w))),
    fun i j => le_max_of_le_right ((Slack.loss_le_arch ..).trans (ha (i,j) w))⟩

variable {X : AV} {σ τ : Type*} {w : World} {K R S : ℝ}

namespace Enough

lemma mono (h : Enough X w K) (hle : K ≤ S) : Enough X w S :=
  ⟨h.base.trans hle, fun i => (h.dup i).trans hle, fun i j => (h.add i j).trans hle⟩

lemma one (h : Enough X w K) : 1 ≤ K := (Slack.one_le ..).trans h.base

lemma pos (h : Enough X w K) : 0 < K := one_pos.trans_le h.one

lemma slack (h : Enough X w K) : X.slack w ≤ K := (slack_le_base ..).trans h.base

lemma loss (h : Enough X w K) : w.loss 2 ≤ K := (two_le_base ..).trans h.base

lemma card (h : Enough X w K) : w.loss (Fintype.card X.ι) ≤ K :=
  (card_le_base ..).trans h.base

end Enough

variable {t : X.Arc σ}

lemma aff_cc_le {i} (hi : X.Peak w t.base i) (j) :
    w.v (MvPowerSeries.constantCoeff (t.aff i j)) ≤ 1 := by
  rw [← Aug.res_series, t.res_aff, PV.aff]
  mist only [hi.eq]

/-- Control in affine charts at residual peaks. -/
structure PeakBound (w : World) (R : ℝ) (t : X.Arc σ) : Prop where
  one : 1 ≤ R
  bound {i} : X.Peak w t.base i → ∀ j, Control w R (t.aff i j) (w.loss 2)

namespace PeakBound

lemma pos (h : PeakBound w R t) : 0 < R := one_pos.trans_le h.one

lemma relax (h : PeakBound w R t) (hle : R ≤ S) : PeakBound w S t :=
  ⟨h.one.trans hle, fun hi j => (h.bound hi j).relax h.pos hle⟩

lemma lift (w : World) (x : X) (hR : 1 ≤ R) : PeakBound w R (X.lift x : X.Arc σ) := by
  refine ⟨hR, fun {i} hi j => ?_⟩
  have hc := aff_cc_le hi j
  rw [PV.lift, PV.Inf.map_aff] at hc ⊢
  rw [Algebra.ofId_apply, MvPowerSeries.algebraMap_apply] at hc ⊢
  rw [MvPowerSeries.constantCoeff_C] at hc
  exact (w.gauss_C _ _).mono (by mist only [hc])

lemma zero (w : World) (hR : 1 ≤ R) : PeakBound w R (0 : X.Arc σ) :=
  lift w 0 hR

variable [Finite σ]

lemma rename [Finite τ] (h : PeakBound w R t) (f : σ → τ) :
    PeakBound w R (t.rename f) :=
  ⟨h.one, fun hi j => by rw [t.rename_aff]; exact (h.bound hi j).rename h.pos f⟩

lemma of_coord (h : ∀ i, Control w R (t.coord i) K)
    (hR : 1 ≤ R) (hK : Enough X w K) : PeakBound w (R * K^6) t := by
  refine ⟨by mist only [hR, hK.one], fun {i} hi j => ?_⟩
  refine (h j).ratio (h i) (one_pos.trans_le hR) hK.one (le_refl 1) ?_
    (t.aff_mul_coord hi.ne j) (aff_cc_le hi j) (by mist only [hR, hK.loss])
  rw [inv_one, t.constantCoeff_coord, hi.eq]
  exact X.one_le_size w _

end PeakBound

end SAV.MX
