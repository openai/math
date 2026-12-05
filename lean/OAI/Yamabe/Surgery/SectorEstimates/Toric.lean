module

public import OAI.Yamabe.Surgery.SectorEstimates.Block
public import OAI.Yamabe.Surgery.ToricCorner.Geometry
public import OAI.Yamabe.Surgery.ToricLabels
public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibration
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
import OAI.Yamabe.Surgery.SectorEstimates.SectorChart
import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationBounds
import OAI.Yamabe.Surgery.ToricCorner.LabelLemmas
import OAI.Yamabe.Surgery.Pants.CollarTopology

namespace OAI

/-!
# From toric high torsion to rectangular witnesses
-/

noncomputable section

namespace Yamabe.Surgery.SectorEstimates
open Manifolds Set
open scoped Matrix Yamabe.NormedInstances

private def label (s : Sector) (b : Bool) : ToricCorner.Sector :=
  if b then s.toricLabel.swap else s.toricLabel

private lemma valid_label (s : Sector) (b : Bool) : (label s b).Valid := by
  cases b
  · exact s.valid_toricLabel
  · exact s.valid_toricLabel.swap

/-! ## Safety from arc restoration

Arc restoration is at a particular seam cuff, when the other coordinate
isn't in its excluded cuff, and the seam momentum isn't too small.
In relevant sectors the pace decoration means we are sufficiently close
to the seam (either by pin or by low transverse position).
-/

section Safety

private lemma safe_shape {i j : Fin 3}
    {p q : ℝ × UnitAddCircle} {a : ℝ}
    (hp : |p.1| < Klein.width) (hq : |q.1| < Klein.width)
    (h : i ≠ 0 → j = 0 → q.1 ≤ a) :
    Pants.cuff i p ∈ Pants.band 0 ∨ Pants.cuff j q ∉ Pants.band 0 ∨
      Pants.depth 0 (Pants.cuff j q) ≤ a := by
  by_cases hi : i = 0
  · subst i
    exact .inl (Pants.cuff_mem_band 0 hp)
  by_cases hj : j = 0
  · subst j
    right; right
    rw [Pants.depth_cuff 0 hq]
    exact h hi rfl
  exact .inr (.inl (disjoint_left.mp (Pants.disjoint_band j 0 hj) (Pants.cuff_mem_band j hq)))

private lemma pace_left :
    ∀ i j : Fin 3, i ≠ 0 → j = 0 →
      (label ⟨⟨false,i⟩,j⟩ false).x.pace = .special ∧
      (label ⟨⟨false,i⟩,j⟩ true).x.pace = .deep := by decide

private lemma pace_right :
    ∀ i j : Fin 3, j ≠ 0 → i = 0 →
      (label ⟨⟨true,i⟩,j⟩ false).x.pace = .deep ∧
      (label ⟨⟨true,i⟩,j⟩ true).x.pace = .special := by decide

private lemma safe_rectangle {S R D x w y : ℝ} {s : Sector} {b : Bool}
    (hr : ToricCorner.Rectangle S R D (label s b).x.pace x y w)
    {p : CornerCoord} (hp : p ∈ box w y)
    (hsmall : p ∈ CornerCoord.box Klein.width) :
    plot (s,b) p ∈ safeBlock S R := by
  rcases s with ⟨⟨_|_,i⟩,j⟩ <;> cases b
  · exact safe_shape (i := i) (j := j) hsmall.1 hsmall.2
      (fun hi hj ↦ hp.2.2.trans (hr.special (pace_left i j hi hj).1))
  · exact safe_shape (i := i) (j := j) hsmall.2 hsmall.1
      (fun hi hj ↦ hp.1.2.trans (hr.deep (pace_left i j hi hj).2))
  · exact safe_shape (i := j) (j := i) hsmall.2 hsmall.1
      (fun hj hi ↦ hp.1.2.trans (hr.deep (pace_right i j hj hi).1))
  · exact safe_shape (i := j) (j := i) hsmall.1 hsmall.2
      (fun hj hi ↦ hp.2.2.trans (hr.special (pace_right i j hj hi).2))

end Safety

section Cost
variable {C S R ε δ : ℝ} {f : ToricCorner.Sector → ℝ → ToricCorner.Vec → ToricCorner.MetricCoefficients}
  (ht : ToricCorner.SectorConditions C S R ε δ f)

/-! ## Metric in both coordinate orders -/

private lemma mom_swap (p : CornerCoord) :
    ToricCorner.switch *ᵥ ToricCorner.momentum p = ToricCorner.momentum p.swap := by
  ext i
  fin_cases i <;> simp [ToricCorner.momentum]

include ht in
private lemma signedCalibration_swap (D : ℝ) {t : ToricCorner.Sector} (hv : t.Valid)
    {p : CornerCoord} (hq : p.InQuadrant) :
    ToricCorner.signedCalibration (f t D) (ToricCorner.momentum p) =
      (ToricCorner.signedCalibration (f t.swap D) (ToricCorner.momentum p.swap)).pull
        (ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) (ℝ × ℝ)).toContinuousLinearMap := by
  rw [ToricCorner.signedCalibration_congr ((ht.swap hv hq.1 hq.2).mono (fun _ e ↦ e D)), ← mom_swap]
  have h := ht.point D (p := ToricCorner.momentum p.swap) hv.swap hq.2 hq.1
  apply ToricCorner.signedCalibration_pull
  · simp
  · rw [mom_swap]
    exact (h.smooth.self_of_nhds.differentiableAt (by simp)).comp _
      (differentiableAt_const D |>.prodMk differentiableAt_id)
  · rw [mom_swap]
    exact h.good
  · intro v
    change ToricCorner.momentumComponent v.swap = _
    ext i
    fin_cases i <;> simp [ToricCorner.momentumComponent]
  · intro v
    have hsymm : ToricCorner.switchᵀ = ToricCorner.switch := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hsymm]
    change ToricCorner.switch *ᵥ ToricCorner.angularComponent v.swap = _
    ext i
    fin_cases i <;> simp [ToricCorner.angularComponent]

include ht in
private lemma metric_swap (D : ℝ) {t : ToricCorner.Sector} (hv : t.Valid)
    {p : CornerCoord} (hq : p.InQuadrant) (v v' : ToricCorner.CornerTangent) :
    (ToricCorner.signedCalibration (f t D) (ToricCorner.momentum p)).metric v v' =
      (ToricCorner.signedCalibration (f t.swap D) (ToricCorner.momentum p.swap)).metric v.swap v'.swap := by
  rw [signedCalibration_swap ht D hv hq]
  rfl

include ht in
private lemma plot_metric {g : Riemannian BlockPoint} {r D : ℝ} (hr : r ≤ Klein.width)
    (s : Sector)
    (hg : ∀ p ∈ CornerCoord.box r, CornerCoord.InQuadrant p →
      Riemannian.pull (BlockPoint.sectorMap s) g p = (ToricCorner.signedCalibration (f s.toricLabel D) (ToricCorner.momentum p)).metric)
    (b : Bool) {p : CornerCoord} (hp : p ∈ CornerCoord.box r)
    (hq : p.InQuadrant) :
    Riemannian.pull (plot (s,b)) g p = (ToricCorner.signedCalibration (f (label s b) D) (ToricCorner.momentum p)).metric := by
  cases b
  · exact hg _ hp hq
  refine ContinuousLinearMap.ext (fun v ↦ ContinuousLinearMap.ext fun v' ↦ ?_)
  change ((g (plot (s,true) p)).pull (diff (plot (s,true)) p)) v v' = _
  rw [diff_plot_true s (box_mono hp hr)]
  have hq' : CornerCoord.InQuadrant p.swap := ⟨hq.2,hq.1⟩
  change Riemannian.pull (BlockPoint.sectorMap s) g p.swap v.swap v'.swap = _
  rw [hg _ (swap_box hp) hq', metric_swap ht D s.valid_toricLabel hq']
  rfl

private lemma radial_reprice {a q y : ℝ} (hC : 1 ≤ C)
    (hy : 0 < y) (hq : y/2 ≤ q) (h : a * q^2 ≤ C) :
    a * y^2 ≤ 4 * C := by
  rcases le_total a 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _)).trans (by linarith)
  calc
    _ ≤ a * (2*q)^2 := by gcongr; linarith
    _ = 4 * (a*q^2) := by ring
    _ ≤ 4 * C := by gcongr

include ht in
private lemma metric_bound (D : ℝ) (hC : 1 ≤ C)
    {t : ToricCorner.Sector} (hv : t.Valid)
    {w y : ℝ} (hy : 0 < y)
    {p : CornerCoord} (hp : p ∈ CornerCoord.box Klein.width)
    (hq : p.InQuadrant) (hpy : y/2 ≤ p.2.1)
    (hw : (f t D (ToricCorner.momentum p)).matrix 0 0 * w^2 ≤ C) :
    Costs (4*C) w y (ToricCorner.signedCalibration (f t D) (ToricCorner.momentum p)).metric := by
  have h := ht.point D (p := ToricCorner.momentum p) hv hq.1 hq.2
  have h' := ht.point D (p := ToricCorner.momentum p.swap) hv.swap hq.2 hq.1
  have hC' : C ≤ 4*C := by linarith
  have hsmall {z : ℝ} (hz : |z| < Klein.width) : z ≤ 1 :=
    le_trans (abs_lt.mp hz).2.le (by norm_num [Klein.width])
  constructor
  · change (ToricCorner.signedCalibration _ _).metric ((1,0),0) ((1,0),0) * _ ≤ _
    rw [ToricCorner.signedCalibration_g_fst h.good]
    simpa using hw.trans hC'
  · change (ToricCorner.signedCalibration _ _).metric ((0,1),0) ((0,1),0) ≤ _
    rw [ToricCorner.signedCalibration_g_fst h.good]
    simpa using (h.angle (hsmall hp.1)).trans hC'
  · rw [metric_swap ht D hv hq]
    change (ToricCorner.signedCalibration _ _).metric ((1,0),0) ((1,0),0) * _ ≤ _
    rw [ToricCorner.signedCalibration_g_fst h'.good]
    simpa using radial_reprice hC hy hpy h'.radial
  · rw [metric_swap ht D hv hq]
    change (ToricCorner.signedCalibration _ _).metric ((0,1),0) ((0,1),0) ≤ _
    rw [ToricCorner.signedCalibration_g_fst h'.good]
    simpa using (h'.angle (hsmall hp.2)).trans hC'

/-! ## Extracting a witness -/

include ht in
private lemma of_bad {r D : ℝ} {g : Riemannian BlockPoint}
    (hC : 1 ≤ C) (hr : r ≤ Klein.width)
    (hw : 2 * ToricCorner.thin R 0.9 < r)
    (s : Sector)
    (hg : ∀ p ∈ CornerCoord.box r, CornerCoord.InQuadrant p →
      Riemannian.pull (BlockPoint.sectorMap s) g p = (ToricCorner.signedCalibration (f s.toricLabel D) (ToricCorner.momentum p)).metric)
    (b : Bool) (p : CornerCoord)
    (hb : ToricCorner.BadZone C S R D (label s b) (f (label s b) D) (ToricCorner.momentum p)) :
    SectorBounds (4*C) S R D g (plot (s,b) p) := by
  obtain ⟨w, hrct, hw'⟩ := hb
  have hs : Size S R D w p.2.1 :=
    ⟨hrct.width_pos, hrct.width_small, hrct.trans_lower, hrct.trans_upper, hrct.bright_or_dark⟩
  refine ⟨(s,b), w, p, rfl, ⟨hrct.xpos, hrct.xpos_le⟩, hs, ?_, ?_⟩
  · intro q hq
    have hsmall := box_mono (hs.small hw hq) hr
    exact ⟨safe_rectangle hrct hq hsmall, plot_core _ hsmall (hs.quad hq)⟩
  · intro q hq
    rw [plot_metric ht hr s hg b (hs.small hw hq) (hs.quad hq)]
    apply metric_bound ht D hC (valid_label s b) hs.trans_pos
      (box_mono (hs.small hw hq) hr) (hs.quad hq) hq.2.1
    apply hw' _ hq.1.1
    · change p.2.1 / 3 ≤ q.2.1
      linarith [hs.trans_pos, hq.2.1]
    · change q.2.1 ≤ 3 * p.2.1
      linarith [hs.trans_pos, hq.2.2]
end Cost

public theorem of_toric {C S R ε δ η r D : ℝ}
    {f : ToricCorner.Sector → ℝ → ToricCorner.Vec → ToricCorner.MetricCoefficients}
    {g : Riemannian BlockPoint}
    (ht : ToricCorner.SectorConditions C S R ε δ f)
    (hC : 1 ≤ C) (hr : r ≤ Klein.width)
    (hw : 2 * ToricCorner.thin R 0.9 < r)
    (hη : 20000 * ε ≤ η)
    (s : Sector)
    (hg : ∀ p ∈ CornerCoord.box r, CornerCoord.InQuadrant p →
      Riemannian.pull (BlockPoint.sectorMap s) g p = (ToricCorner.signedCalibration (f s.toricLabel D) (ToricCorner.momentum p)).metric)
    {p : CornerCoord}
    (_hbox : p ∈ CornerCoord.box r)
    (hq : p.InQuadrant) :
    (ToricCorner.signedCalibration (f s.toricLabel D) (ToricCorner.momentum p)).torsion.norm ≤ η ∨
    SectorBounds (4*C) S R D g (BlockPoint.sectorMap s p) := by
  rcases ht.classify D (p := ToricCorner.momentum p) s.valid_toricLabel hq.1 hq.2 with h|h|h
  · left
    apply (ToricCorner.signedCalibration_tau_norm (ht.point D s.valid_toricLabel hq.1 hq.2).good).trans
    linarith [h.1,h.2]
  · exact .inr (of_bad ht hC hr hw s hg false p h)
  · rw [mom_swap] at h
    exact .inr (of_bad ht hC hr hw s hg true p.swap h)

end Yamabe.Surgery.SectorEstimates

end
end OAI
