module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.CauchyBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.MarkingCovariance
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.DiscBounds

/-!
# Cauchy bounds from analytic Fourier frames

The analytic Fourier frame has a norm bound independent of the permutation representation
dimension. Its Taylor expansion and monodromy covariance give the required transition estimates.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.Analysis.Fourier

open Polylogarithm Shape AnalyticJets Matrix Metric Filter PowerSeries PolyAction
open OAI.NumberTheory.Transcendence.Schanuel Leakage Presentation
open Real (exp)
open scoped Matrix.Norms.L2Operator Topology

namespace IsDirectedWalk

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ} [NeZero N]
variable {m : Type} [Fintype m] [DecidableEq m]

/-! ### RegisterFamily calculations -/

section
variable {J : Type} [Fintype J] [DecidableEq J]
variable (ζ : ℂ) (P : (J → ZMod N) → Equiv.Perm m)

lemma characterMatrix_analytic_expansion {w : ℂ → J → ℂ} {a : ℂ}
    (h : ∀ j, AnalyticAt ℂ (fun z => w z j) a) :
    AnalyticAt ℂ (fun z => characterMatrix ζ P (w z)) a ∧
    (a = 0 → expansion (fun z => characterMatrix ζ P (w z)) =
      characterMatrix ζ P (fun j => taylorSeries 0 (fun z => w z j))) := by
  let A := analyticAtSubalgebra a
  let W (j : J) : A := ⟨fun z => w z j, h j⟩
  let ev (z : ℂ) := (Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp A.val
  have e : (fun z => characterMatrix ζ P (w z)) =
      fun z => (characterMatrix ζ P W).map (ev z) :=
    funext fun z => (map_characterMatrix (ev z) ζ P W).symm
  rw [e]
  refine ⟨analyticAt_l2.mpr (fun k l => (characterMatrix ζ P W k l).property), ?_⟩
  rintro rfl
  exact map_characterMatrix (taylorSeriesHom 0) ζ P W

variable {ζ}

lemma spectralProjector_bound (hζ : IsPrimitiveRoot ζ N) (j : J → ZMod N) :
    ‖spectralProjector ζ P j‖ ≤ 1 := by
  rw [spectralProjector, norm_smul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity), mul_one]
  apply le_trans _ (show (∑ _ : J → ZMod N, (1 : ℝ)) ≤ _ from by simp)
  refine norm_sum_le_of_le _ fun d _ => ?_
  rw [norm_smul, norm_pow, hζ.norm'_eq_one (NeZero.ne _), one_pow, one_mul]
  exact Equiv.norm_pmat_le _

variable (J N) in
def cost (r : ℝ) : ℝ :=
  ∑ j : J → ZMod N, ∏ k, r ^ (j k).val

lemma characterMatrix_bound (hζ : IsPrimitiveRoot ζ N) {w : J → ℂ} {r : ℝ}
    (h : ∀ k, ‖w k‖ ≤ r) :
    ‖characterMatrix ζ P w‖ ≤ exp (cost N J r) := by
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (spectralProjector_bound P hζ j))
  rw [norm_prod]
  simp only [norm_pow]
  gcongr with k
  exact h k

end

/-! ### Evaluations -/

variable {H B : ℝ} (p : GL s.Wire (ZMod N) →* Equiv.Perm m)
local notation "J" => s.Sheet c i (ZMod N)
local notation "ζ" => spin (1 / N)

def radius (N : ℕ) (B : ℝ) := exp (‖tatePeriod‖ * (B/N))

variable (c i N) in
def K (B : ℝ) := cost N J (radius N B) + cost N Unit (radius N B)

omit [NeZero N] in
lemma radius_bound {z : ℂ} (h : ‖z‖ ≤ B) : ‖spin (z/N)‖ ≤ radius N B := by
  unfold spin radius
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_mul, norm_div, Complex.norm_natCast]
  gcongr

omit [NeZero N] in
lemma inv_radius_bound {z : ℂ} (h : ‖z‖ ≤ B) : ‖(spin (z/N))⁻¹‖ ≤ radius N B := by
  rw [← spin_neg, ← neg_div]
  exact radius_bound (by rwa [norm_neg])

def F (l : ℂ) (w : J → ℂ) :=
  frameMatrix p ζ (spin (l/N)) (fun j => spin (w j/N))

def G (l : ℂ) (w : J → ℂ) :=
  frameMatrixInv p ζ (spin (l/N)) (fun j => spin (w j/N))

lemma FG (l : ℂ) (w : J → ℂ) : F p l w * G p l w = 1 :=
  frameMatrix_mul_inv p (spin_primitive _) (mul_inv_cancel₀ (spin_ne _))
    (fun _ => mul_inv_cancel₀ (spin_ne _))

lemma F_bound {l : ℂ} {w : J → ℂ} (hl : ‖l‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B) :
    ‖F p l w‖ ≤ exp (K c i N B) :=
  mul_exp
    (characterMatrix_bound _ (spin_primitive _) (fun j => radius_bound (hw j)))
    (characterMatrix_bound _ (spin_primitive _) (fun _ => radius_bound hl))

lemma G_bound {l : ℂ} {w : J → ℂ} (hl : ‖l‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B) :
    ‖G p l w‖ ≤ exp (K c i N B) := by
  rw [K, add_comm]
  exact mul_exp
    (characterMatrix_bound _ (spin_primitive _) (fun _ => inv_radius_bound hl))
    (characterMatrix_bound _ (spin_primitive _) (fun j => inv_radius_bound (hw j)))

section
variable {l : ℂ → ℂ} {w : ℂ → s.Sheet c i (ZMod N) → ℂ} {z : ℂ}
variable (al : AnalyticAt ℂ l z)
variable (aw : ∀ j, AnalyticAt ℂ (fun t => w t j) z)
include al aw

lemma analytic_F : AnalyticAt ℂ (fun t => F p (l t) (w t)) z ∧
    (z = 0 → expansion (fun t => F p (l t) (w t)) =
      frameMatrix p ζ (taylorSeries 0 (fun t => spin (l t/N)))
        (fun j => taylorSeries 0 (fun t => spin (w t j/N)))) := by
  have a := characterMatrix_analytic_expansion ζ (sheetAction p c i)
    (w := fun t j => spin (w t j/N)) (fun j => spin_ana_comp (aw j).div_const)
  have b := characterMatrix_analytic_expansion ζ (translationAction p i)
    (w := fun t _ => spin (l t/N)) (fun _ => spin_ana_comp al.div_const)
  refine ⟨AnalyticJets.analytic_mul a.1 b.1, ?_⟩
  rintro rfl
  unfold F frameMatrix
  rw [expansion_mul a.1 b.1, a.2 rfl, b.2 rfl]

lemma analytic_G : AnalyticAt ℂ (fun t => G p (l t) (w t)) z :=
  analytic_mul
    (characterMatrix_analytic_expansion _ _
      (fun _ => (spin_ana_comp al.div_const).inv (spin_ne _))).1
    (characterMatrix_analytic_expansion _ _
      (fun j => (spin_ana_comp (aw j).div_const).inv (spin_ne _))).1

end

/-! ### Within tubes -/

variable (i) in
def logs (x : s.Q → ℂ) (z : ℂ) := coordinateLog i x (z + spin (x i))

variable (c i N) in
def pages (x : s.Q → ℂ) (z : ℂ) (j : J) := principalSheetLog (dot j.1.val (logs i x z)) j.2

variable (c i) in
def analyticFrame (x : s.Q → ℂ) : LocalFrame m where
  base := spin (x i)
  fore z := F p (logs i x z i) (pages c i N x z)
  aft z := G p (logs i x z i) (pages c i N x z)

variable {x y : s.Q → ℂ} {z : ℂ}
local notation "disk" => closedBall (0 : ℂ) (exp (-H))

lemma center_mem : (0 : ℂ) ∈ disk := mem_closedBall_self (Real.exp_nonneg _)

lemma logs_zero : logs i x 0 = x := by simp [logs]

lemma dist_base (hz : z ∈ disk) (a : ℂ) : dist (z+a) a ≤ exp (-H) := by
  simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hz

section
variable (hx : s.Tube c i N H B x)
include hx

omit [NeZero N] in
lemma spin_logs (hz : z ∈ disk) : spin (logs i x z i) = z + spin (x i) := by
  refine spin_coordinateLog _ _ fun h => ?_
  have := (dist_base hz (spin (x i))).trans_lt hx.away
  rw [h, dist_zero_left] at this
  exact lt_irrefl _ this

omit [NeZero N] in
lemma letters (hz : z ∈ disk) : ∀ a ∈ s.active c i, ‖spin (dot a (logs i x z))‖ < 1 :=
  fun _ ha => hx.letters _ (dist_base hz _) _ ((Finset.mem_filter.mp ha).1)

lemma good (hz : z ∈ disk) : (analyticRoots c i N (logs i x z)).Good ζ :=
  analyticRoots_good _ _ (letters hx hz)

lemma center_good : (analyticRoots c i N x).Good ζ := by
  simpa only [logs_zero] using good hx center_mem

omit [NeZero N] in
lemma analytic_logs (hz : z ∈ disk) (j : s.Q) : AnalyticAt ℂ (fun t => logs i x t j) z := by
  have a : AnalyticAt ℂ (logs i x) z :=
    (coordinateLog_ana ((dist_base hz _).trans_lt hx.away)).comp (f := fun t => t + spin (x i))
      (analyticAt_id.add analyticAt_const)
  exact analyticAt_pi_iff.mp a j

lemma analytic_pages (hz : z ∈ disk) (j : J) :
    AnalyticAt ℂ (fun t => pages c i N x t j) z :=
  (principalSheetLog_ana (letters hx hz _ j.1.property) j.2).comp (f := fun t => dot j.1.val (logs i x t))
    (dot_ana _ (analyticAt_pi_iff.mpr (analytic_logs hx hz)))

lemma safe (hb : ‖spin (x i)‖ ≤ exp H) :
    BoundedFrame H (K c i N B) (analyticFrame c i p x) := by
  have fore : Meromorphic.Disk 0 H (K c i N B) (analyticFrame c i p x).fore :=
    fun z hz => ⟨(analytic_F p (analytic_logs hx hz i) (analytic_pages hx hz)).1,
      F_bound p ((norm_le_pi_norm _ _).trans (hx.log_bound _ (dist_base hz _)))
        (hx.principalSheetLog_bound _ (dist_base hz _))⟩
  have aft : Meromorphic.Disk 0 H (K c i N B) (analyticFrame c i p x).aft :=
    fun z hz => ⟨analytic_G p (analytic_logs hx hz i) (analytic_pages hx hz),
      G_bound p ((norm_le_pi_norm _ _).trans (hx.log_bound _ (dist_base hz _)))
        (hx.principalSheetLog_bound _ (dist_base hz _))⟩
  refine ⟨hb, fore, aft, ?_⟩
  have e : (fun z => (analyticFrame c i p x).fore z * (analyticFrame c i p x).aft z) = (fun _ => 1) :=
    funext fun _ => FG p _ _
  rw [← expansion_mul fore.analytic aft.analytic, e]
  refine Matrix.ext fun k l => ?_
  simp [expansion, MumfordTate.L.matSeries, Matrix.one_apply]

local notation "knot" x:max => EndpointRoots.expand (analyticRoots c i N x) ζ

lemma expand_v (j : s.Q) :
    ((knot x).v j).val = taylorSeries 0 (fun z => spin (logs i x z j/N)) := by
  by_cases h : j = i
  · subst j
    apply (center_good hx).v_eq
    · rw [constantCoeff_taylorSeries, logs_zero]
      rfl
    dsimp only [analyticRoots]
    rw [← taylorSeries_fun_pow (spin_ana_comp (analytic_logs hx center_mem i).div_const),
      ite_eq_left rfl, spin_div_pow]
    have e : (fun z => spin (logs i x z i/N) ^ N) =ᶠ[𝓝 0] (fun z => z + spin (x i)) := by
      filter_upwards [closedBall_mem_nhds _ (Real.exp_pos (-H))] with z hz
      rw [spin_div_pow, spin_logs hx hz]
    rw [taylorSeries_congr e, taylorSeries_comp_add_const _ _ (fun z => z),
      taylorSeries_fun_id, zero_add, add_comm]
  · simp_rw [logs, coordinateLog_still h, taylorSeries_const]
    exact (center_good hx).v_of_ne h

lemma expand_w (j : J) :
    ((knot x).w j).val = taylorSeries 0 (fun z => spin (pages c i N x z j/N)) := by
  apply (center_good hx).w_eq
  · rw [constantCoeff_taylorSeries, pages, logs_zero]
    rfl
  let v (k : s.Q) (z : ℂ) := spin (logs i x z k/N)
  have av (k : s.Q) : AnalyticAt ℂ (v k) 0 :=
    spin_ana_comp (analytic_logs hx center_mem k).div_const
  have e : (fun z => spin (pages c i N x z j/N) ^ N) =ᶠ[𝓝 0]
      (fun z => 1 - ζ ^ (-j.2).val * ∏ k, v k z ^ (j.1.val k)) := by
    filter_upwards [closedBall_mem_nhds _ (Real.exp_pos (-H))] with z hz
    have h := (good hx hz).w_pow j
    rw [monoEval_prod] at h
    exact h
  have ap := Finset.univ.analyticAt_fun_prod (fun k _ => (av k).fun_pow (j.1.val k))
  rw [← taylorSeries_fun_pow (spin_ana_comp (analytic_pages hx center_mem j).div_const),
    taylorSeries_congr e,
    taylorSeries_fun_sub analyticAt_const (analyticAt_const.fun_mul ap),
    taylorSeries_const, map_one, taylorSeries_const_mul,
    taylorSeries_fun_prod (fun k _ => (av k).fun_pow _), monoEval_prod]
  simp only [taylorSeries_fun_pow (av _), expand_v hx]
  rfl

lemma fore :
    expansion (analyticFrame c i p x).fore = seriesFrame p ζ (knot x) := by
  rw [seriesFrame, expand_v hx, funext (expand_w hx)]
  exact (analytic_F p (analytic_logs hx center_mem i) (analytic_pages hx center_mem)).2 rfl

lemma aft (hb : ‖spin (x i)‖ ≤ exp H) :
    expansion (analyticFrame c i p x).aft = seriesFrameInv p ζ (knot x) := by
  have e := (safe p hx hb).inv
  rw [fore p hx] at e
  conv_lhs =>
    rw [← one_mul (expansion _), ← seriesFrameInv_mul p (spin_primitive _) (knot x),
        mul_assoc, e, mul_one]

lemma localTransport_eq_torusTransport (hy : s.Tube c i N H B y) (hb : ‖spin (x i)‖ ≤ exp H)
    (D : ℕ) :
    localTransport D (analyticFrame c i p x) (analyticFrame c i p y) = (torusTransport c i D p x y).val := by
  rw [torusTransport, rootTransport_val _ _ (spin_primitive _), transitionMatrix_def, localTransport, fore p hy, aft p hx hb]
  simp only [analyticFrame, EndpointRoots.expand_x, analyticRoots, spin_div_pow]

end

/-! ### Logarithmic disks and Fourier transport -/

lemma jump {L : s.Label c i N} {t : Circle}
    {l : s.Q → ℂ} {w : J → ℂ}
    (hl : l = logs i x z + Pi.single i (L.d t : ℂ))
    (hw : ∀ j, w j = principalSheetLog (dot j.1.val l) j.2 + (L.wind t j : ℂ)) :
    F p (l i) w = (p (L.jump t)).pmat ℂ * (analyticFrame c i p x).fore z := by
  dsimp only [analyticFrame, F, Label.jump]
  apply frameMatrix_continue _ (spin_primitive _)
  · rw [hl, Pi.add_apply, Pi.single_eq_same, spin_div_add_int]
  · intro j
    rw [hw, hl, principalSheetLog_dot_add_single, spin_div_add_int]
    simp only [pages, relabel_apply, dot_single, Units.val_one, one_mul]

variable {ι : Type} {cl : ThermalScale ι} {V : ThermalReg cl}

lemma fetch (action : Action s N V) (a : ι)
    (hH : 100 ≤ H) {menu : Finset (s.Label c i N)} (h : HasLogDisks H B menu x y) :
    HasFrameDisks a H (K c i N B) (analyticFrame c i (action a) x) (analyticFrame c i (action a) y)
      (masks action menu) := by
  intro z hz hz'
  have hd : z ∈ disk := mem_closedBall_zero_iff.mpr (hz.trans
    (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨L,hL,l,w,T⟩ := h.ask (z + spin (y i))
    (by rwa [dist_eq_norm, add_sub_cancel_right])
    (by rw [dist_eq_norm, add_sub_assoc]; exact hz')
  refine ⟨stitch action L, (mem_masks ..).mpr ⟨_,hL,rfl⟩,
    fun t => spin (l t i) - spin (x i), fun t => F (action a) (l t i) (w t), ?_⟩
  have e : l 0 = logs i y z := T.log_start
  exact {
    path := fun t ht => (spin_ana_comp (analyticAt_pi_iff.mp (T.log_ana t ht) i)).sub
      analyticAt_const
    frame := fun t ht => (analytic_F _ (analyticAt_pi_iff.mp (T.log_ana t ht) i)
      (analyticAt_pi_iff.mp (T.principalSheetLog_ana t ht))).1
    bound := fun t ht => F_bound _
      ((norm_le_pi_norm _ _).trans (T.log_bound t ht))
      (fun _ => (norm_le_pi_norm _ _).trans (T.principalSheetLog_bound t ht))
    away := fun t ht => by rw [← dist_eq_norm]; exact T.away t ht
    near := fun t ht => by rw [← dist_eq_norm]; exact T.near t ht
    center := by rw [e, spin_logs h.tube_right hd, add_sub_assoc]; rfl
    start := by rw [funext T.principalSheetLog_start, e]; rfl
    finish := fun t ht => jump _
      (by rw [logs, sub_add_cancel]; exact T.log_exit t ht) (T.principalSheetLog_exit t ht)
  }

end IsDirectedWalk

open IsDirectedWalk in
public theorem CauchyTransportEstimates.holds : CauchyTransportEstimates := by
  intro ι cl s N _ c i V p D _ x y m η H B hH _ tune h
  apply blueprint (K := K c i N B) hH tune
  filter_upwards [h] with a ha
  obtain ⟨hx,hy,hs,ht⟩ := ha
  exact ⟨_, _, safe (p a) ht.tube_left hx, safe (p a) ht.tube_right hy,
    localTransport_eq_torusTransport (p a) ht.tube_left ht.tube_right hx _,
    fetch p a hH hs, fetch p a hH ht⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
