module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Packing
public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.CenterBound

/-!
# Theta transport in a modular chart

An approximate minimizer for the theta distance yields a near-optimal
state at the target. The logarithmic precision on successful exit arcs
is proportional to Y + n, where Y bounds the height and n counts digits.
A second moment estimate controls the cost of the exceptional arcs.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

open Circuit CAT EllipticTwist DiskExit PhaseTest Real StateSpace Metric MeasureTheory
open scoped MatrixGroups UpperHalfPlane

variable {C₀ : ℝ} (F : ThetaScale C₀)

def swing (γ : SL(2, ℤ)) : F.A (Line F.n) → F.A (Line F.n) :=
  run (motion F.n γ)

def Near (v : ℍ) (a : CompactRegion) : Prop :=
  ‖(v : ℂ) - (a.1 : ℂ)‖ ≤ Real.exp (-F.H)

lemma radius_small {L : ℝ} (h : 8 * F.k ≤ L) :
    Real.exp (-L) ≤ 1/8 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [F.k₁, add_one_le_exp L])

lemma radius_exit {L : ℝ} (h : 8 * F.k ≤ L) :
    ‖F.alpha‖ * 2 * Real.exp (-L) ≤ Real.exp (-4 * F.k) := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add]
  linarith [F.alpha_one, F.k₁, add_one_le_exp (-4 * F.k + L)]

namespace Near

variable {F : ThetaScale C₀} {v : ℍ} {a : CompactRegion} (h : F.Near v a)
include h

lemma norm : ‖(v : ℂ)‖ ≤ 5 :=
  (norm_le_norm_sub_add _ _).trans
    ((add_le_add (le_trans h (F.radius_small F.kH)) a.2.1).trans (by norm_num))

lemma high : v.im ≤ 5 := (Complex.im_le_norm _).trans h.norm

lemma tile (hy : 5 ≤ F.Y) : InTile F.Y v := by
  refine ⟨?_, h.high.trans hy, (Complex.abs_re_le_norm _).trans h.norm⟩
  have d : |(v:ℂ).im - (a.1:ℂ).im| ≤ 1/8 :=
    (Complex.abs_im_le_norm ((v:ℂ) - (a.1:ℂ))).trans
      (le_trans h (F.radius_small F.kH))
  change |v.im - a.1.im| ≤ _ at d
  linarith [a.2.2, (abs_le.mp d).1]

lemma inspect (γ y) :
    ‖F.inspect γ a.1 y - F.inspect γ v y‖ ≤ Real.exp (-4 * F.k) := by
  rw [← dist_eq_norm, dist_comm]
  refine (F.ask_dist ..).trans ?_
  rw [dist_eq_norm]
  exact le_trans h (exp_le_exp.mpr (by linarith [F.k₀, F.kH]))

end Near

/-- Convenient piece of the proxy behaviour, including
low-distance witnesses in modular charts. -/
structure ThetaApproximation where
  D : ℍ → F.A (Line F.n) → ℝ
  upper (τ) (x y) : D τ x ≤ D τ y + dist y x
  lower (τ) (x y) : dist x y ≤ D τ x + D τ y
  disk (t : ℂ → ℍ) (hol : AnalyticOnNhd ℂ (fun z => (t z : ℂ)) (closedBall 0 1))
      (u : C(Circle, F.A (Line F.n))) :
    Continuous (fun z : Circle => D (t z) (u z)) ∧
    D (t 0) (wCenter u) ≤ ∫ z : Circle, D (t z) (u z) ∂circleMeasure
  look (τ : ℍ) (γ : SL(2, ℤ)) (h : InTile F.Y (γ • τ)) :
    ∃ x, D τ x ≤ F.m ∧ dist (F.swing γ x) F.step ≤ 100 * F.R ∧
      ∀ a : CompactRegion, F.Near (γ • τ) a → F.NearOptimal a.1 (F.swing γ x)

/-! ### Cost estimates -/

lemma m_le_k : F.m ≤ F.k := F.m_le.trans F.R_le_k

lemma k_le_total : F.k ≤ F.Y + F.n :=
  F.kY.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma Room.poly {F : ThetaScale C₀} (h : F.Room 1) :
    F.Y + F.n ≤ F.k ^ 2 := by
  rw [sq]
  simpa only [one_mul] using le_trans h (mul_le_mul_of_nonneg_left F.m_le_k F.k₀.le)

private lemma tariff_bound {v : ℍ} (hv : v.im ≤ F.Y) :
    EllipticTwist.tariff v F.coarse F.level + F.k ≤ 8 * (F.Y + F.n) := by
  unfold EllipticTwist.tariff level
  push_cast
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  have s : (F.n : ℝ) = F.focus + F.coarse := by exact_mod_cast F.split_focus
  have h : Real.log 2 ≤ 1 :=
    (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith [F.kY, F.k₁, mul_le_of_le_one_right (by positivity : 0 ≤ (F.focus : ℝ) + 1) h]

/-- Choose log precision for proxy fee constant `J` and
exit moment constant `E`. -/
private lemma precision {J E p : ℝ} (hj : 0 ≤ J) (he : 0 ≤ E)
    (hJ : 8 * J ≤ p) (hE : 8 * E ≤ p) (hp : 8 ≤ p) (hr : F.Room (p^2))
    {v : ℍ} (hv : v.im ≤ F.Y) :
    ∃ L : ℝ,
      8 * F.k ≤ L ∧
      J * (EllipticTwist.tariff v F.coarse F.level + F.k) ≤ L ∧
      J * (L / F.k + 1) ≤ F.m ∧
      ‖F.alpha‖^2 * (E * v.im * (v.im + L)) ≤ v.im * F.m := by
  let L := p * (F.Y + F.n)
  have t := F.k_le_total
  have l : 8 * F.k ≤ L := mul_le_mul hp t F.k₀.le (by linarith)
  have l₀ : 0 ≤ L := by linarith [F.k₀]
  have pl : p * L ≤ F.k * F.m := by
    unfold L; rw [← mul_assoc, ← sq]; exact hr
  have tp := F.k₀.le.trans t
  refine ⟨L, l, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (F.tariff_bound hv) hj).trans ?_
    rw [← mul_assoc, mul_comm J]
    exact mul_le_mul_of_nonneg_right hJ tp
  · have tk : F.k ≤ L := by linarith [F.k₀]
    rw [div_add_one F.k₀.ne', ← mul_div_assoc, div_le_iff₀ F.k₀, mul_comm F.m]
    refine le_trans ?_ pl
    linarith only [mul_le_mul_of_nonneg_left tk hj,
      mul_le_mul_of_nonneg_right (show 2 * J ≤ p by linarith) l₀]
  · have vi := v.im_pos
    have vl : v.im ≤ L :=
      (hv.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
        (le_mul_of_one_le_left tp (by linarith))
    apply le_of_mul_le_mul_right _ F.k₀
    calc
      _ = v.im * (‖F.alpha‖^2 * F.k * E * (v.im + L)) := by ring
      _ ≤ v.im * (4 * E * (L + L)) := by
        have := F.alpha_sq
        gcongr
      _ = v.im * (8 * E * L) := by ring
      _ ≤ v.im * (F.k * F.m) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hE l₀).trans pl) vi.le
      _ = _ := by ring

private lemma pass_bound {p K B w : ℝ} (hk : 1 ≤ K)
    (hK : 4 * K ≤ p) (hr : F.Room (p^2))
    (hw : w ≤ 1) (hm : ‖F.alpha‖^2 * B ≤ 5 * F.m) :
    K * √(1 + ‖F.alpha‖^2 * B + w) ≤ F.m := by
  have k₀ : 0 ≤ K := by linarith
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show _ ≤ 16 * F.m by linarith [F.m₁])) k₀).trans ?_
  apply le_of_sq_le_sq _ F.m₀.le
  rw [mul_pow, Real.sq_sqrt (by linarith [F.m₀])]
  have h := (pow_le_pow_left₀ (by positivity) hK 2).trans hr.m
  linarith only [mul_le_mul_of_nonneg_right h F.m₀.le]

private lemma rough_cost {w : ℝ} (hw : w ≤ 1) :
    F.R + 32 * √(1 + Real.log (F.k ^ 3) + w) ≤ 100 * F.R := by
  have b : √(1 + Real.log (F.k ^ 3) + w) ≤ 3 * F.R := by
    rw [Real.sqrt_le_iff, Real.log_pow, ← F.R_sq]
    push_cast
    constructor <;> nlinarith [F.R₁]
  linarith [F.R₀]

private lemma port_rough (hr : F.Room 8) (γ : SL(2, ℤ))
    {v : ℍ} (hv : InTile F.Y v)
    {r B ε : ℝ} (P : SimultaneousExit F.PackingIndex v r (F.location γ v) B ε)
    (small : ‖F.alpha‖ * 2 * r ≤ exp (-4 * F.k))
    (hm : ‖F.alpha‖^2 * B ≤ v.im * F.m) (hw : width F.Book * ε ≤ 1) :
    dist (portrait F.A F.coarse γ P) (F.A.read (F.index γ) 1) ≤ 100 * F.R := by
  have hk : 8 ≤ F.k := hr.m.trans F.m_le_k
  have vi : v.im ≤ F.k ^ 2 := hv.2.1.trans <|
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (hr.mono (by norm_num : (1 : ℝ) ≤ 8)).poly
  have k₃ := one_le_pow₀ (n := 3) F.k₁
  refine ((F.code γ hv.1).rough F.A P k₃ ?_ ?_ ?_).trans (F.rough_cost hw)
  · exact small.trans ((exp_le_one_iff.mpr (by linarith)).trans k₃)
  · intro y
    refine (F.ask_norm (v:ℂ) _).trans ?_
    have hn : ‖(v:ℂ)‖ ≤ 5 + v.im :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hv.2.2
        (abs_of_pos v.im_pos).le)
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg F.k)]
  · refine hm.trans ((mul_le_mul vi F.m_le_k F.m₀.le (sq_nonneg _)).trans ?_)
    rw [← pow_succ]
    exact le_self_pow₀ k₃ (by decide)

private lemma view_dist (γ : SL(2, ℤ)) (x : F.A F.Book) :
    dist (run (F.view γ) x) F.step = dist x (F.A.read (F.index γ) 1) := by
  have i : F.index γ ∘ (F.view γ).symm = F.score := by funext; simp [index]
  have e : run (F.view γ) (F.A.read (F.index γ) 1) = F.step := by
    rw [F.step_eq, F.A.run_read _ _ zero_le_one, i]
  rw [← e, dist_run]

private lemma choose_eps (a b : ℝ) : ∃ ε > 0, a * ε ≤ 1 ∧ b * ε ≤ 1 := by
  obtain ⟨ε, h, hh⟩ := exists_pos_mul_lt zero_lt_one (max a b)
  exact ⟨ε, h, (mul_le_mul_of_nonneg_right (le_max_left ..) h.le).trans hh.le,
    (mul_le_mul_of_nonneg_right (le_max_right ..) h.le).trans hh.le⟩

/-! ### Construction -/

theorem lens_available [ControlLaw]
    (he : Elliptic) (hp : HasComparison) (hk : CenterEstimate)
    (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, ∀ G : ThetaScale c, G.Room C → Nonempty G.ThetaApproximation := by
  obtain ⟨E, he, exit⟩ := he
  obtain ⟨J, hj, proxies⟩ := hp c hc
  obtain ⟨K, hk, pass⟩ := hk c hc
  let p := 8 * (1 + E + J + K)
  have hp : 8 ≤ p := by unfold p; linarith
  have hJ : 8 * J ≤ p := by unfold p; linarith
  have hE : 8 * E ≤ p := by unfold p; linarith
  have hK : 4 * K ≤ p := by unfold p; linarith
  refine ⟨p^2, ?_⟩
  intro G hr
  obtain ⟨z⟩ := proxies _ _ G.T G.coarse G.level G.PackingIndex G.spot
    G.level_pos G.spot_off G.spot_level
  refine ⟨⟨fun τ x => z.D τ (run G.bind x), ?_, ?_, ?_, ?_⟩⟩
  · intro τ x y
    simpa only [dist_run] using z.upper τ (run G.bind x) (run G.bind y)
  · intro τ x y
    simpa only [dist_run] using z.lower τ (run G.bind x) (run G.bind y)
  · intro t hol u
    let u' : C(Circle, G.A G.Book) :=
      ⟨_, (continuous_run G.bind).comp u.continuous⟩
    rw [(PreservesInterpolation.wMap_run G.bind).map u u' (fun _ => rfl)]
    exact z.disk t hol.continuousOn (hol.differentiableOn.mono ball_subset_closedBall) u'
  intro τ γ hv
  have j : 0 ≤ J := zero_le_one.trans hj
  obtain ⟨L,hl,hL,hp',hm⟩ := G.precision j he.le hJ hE hp hr hv.2.1
  have l : 0 ≤ L := (mul_nonneg (by norm_num) G.k₀.le).trans hl
  obtain ⟨ε,hε,hw,hw'⟩ := choose_eps (width G.Book) (√(width G.PackingIndex))
  have disks := exit (γ • τ) hv.1 _ (exp_pos (-L))
  rw [log_exp, abs_neg, abs_of_nonneg l] at disks
  obtain ⟨P⟩ := disks.cast hv.1 (exp_pos _) (G.radius_small hl) (G.location γ (γ • τ)) hε
  let y := portrait G.A G.coarse γ P
  refine ⟨run G.bind.symm y, ?_, ?_⟩
  · have e : run G.bind (run G.bind.symm y) = y := run_inv G.bind.symm y
    rw [e]
    exact (z.exacting τ γ hv.1 hL P).trans
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hw') j).trans hp')
  have eq : G.swing γ (run G.bind.symm y) = run (G.view γ) y :=
    (run_seq G.bind.symm (motion G.n γ) y).symm
  rw [eq, G.view_dist]
  have rs := G.radius_exit hl
  refine ⟨G.port_rough (hr.mono (by nlinarith only [hp])) γ hv P rs hm hw, ?_⟩
  intro a ha
  obtain ⟨lo, d, fee⟩ := pass G.T (G.code γ hv.1) P rs (G.inspect γ a.1)
    (fun _ => (G.ask_norm' a.2.1 _).trans (by norm_num))
    (ha.inspect γ)
  have b := G.pass_bound hk hK hr hw
    (hm.trans (mul_le_mul_of_nonneg_right ha.high G.m₀.le))
  refine ⟨lo.run _, ?_, ?_⟩
  · rw [G.T.pay_run]; exact fee.trans b
  · rw [G.view_dist]; exact d.trans (add_le_add le_rfl b)

/-! ### Return disks -/

lemma dist_swing (γ : SL(2, ℤ)) (x y) :
    dist (F.swing γ x) (F.swing γ y) = dist x y := dist_run ..

lemma swing_one (x) : F.swing 1 x = x := by
  rw [swing, map_one]
  exact run_id x

lemma swing_mul (γ δ) (x) : F.swing (γ * δ) x = F.swing γ (F.swing δ x) := by
  rw [swing, map_mul]
  exact run_seq (motion F.n δ) (motion F.n γ) x

lemma step_cold (hr : F.Room 1) :
    dist F.step (F.A.anchor _ 0) ≤ 2 * F.k := by
  have n : (F.n : ℝ) ≤ F.k ^ 2 :=
    (le_add_of_nonneg_left F.Y₀.le).trans hr.poly
  apply le_of_sq_le_sq _ (by linarith [F.k₀])
  rw [F.step_eq, ← F.A.read_zero F.score, F.A.dist_read_sq _ zero_le_one le_rfl,
    sub_zero, one_pow, one_mul]
  refine (shannon_le_width F.score).trans ?_
  rw [Line.width_eq]
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg F.n)]

lemma NearOptimal.step_rough {F : ThetaScale C₀} {v x} (hx : F.NearOptimal v x) :
    dist x F.step ≤ 2 * F.R :=
  hx.dist_le.trans (by linarith [F.m_le])

lemma nearOptimal_swing (hr : F.Room 1) {v x} (hx : F.NearOptimal v x) (γ) :
    dist (F.swing γ x) x ≤ 8 * F.k := by
  let y := F.A.anchor (Line F.n) 0
  have e : F.swing γ y = y := F.A.run_anchor _ _
  have b : dist x y ≤ 4 * F.k :=
    (dist_triangle ..).trans ((add_le_add hx.step_rough (F.step_cold hr)).trans
      (by linarith [F.R_le_k]))
  refine (dist_triangle_right _ _ y).trans ?_
  have s := F.dist_swing γ x y
  rw [e] at s
  rw [s]
  linarith

namespace ThetaApproximation

variable {F : ThetaScale C₀} (l : F.ThetaApproximation)

include l

lemma exists_nearOptimal (hy : 5 ≤ F.Y) (a : CompactRegion) : ∃ x, F.NearOptimal a.1 x := by
  have h : F.Near ((1 : SL(2, ℤ)) • a.1) a := by
    rw [one_smul, Near, sub_self, norm_zero]; exact (exp_pos _).le
  obtain ⟨x,-,-,e⟩ := l.look _ _ (h.tile hy)
  exact ⟨_, e a h⟩

/-- Rough tile control for bad arcs. -/
lemma poor (τ : ℍ) (δ g : SL(2, ℤ))
    (cost : 2 * √(motionCost δ) ≤ F.R)
    (ht : InTile F.Y (δ • g⁻¹ • τ))
    {v x} (hx : F.NearOptimal v x) :
    l.D τ (F.swing g x) ≤ 104 * F.R := by
  rw [← mul_smul] at ht
  obtain ⟨y,hy,d,-⟩ := l.look _ _ ht
  have s : dist (F.swing δ F.step) F.step ≤ F.R :=
    (F.step_motion δ).trans cost
  have u : dist (F.swing δ x) F.step ≤ 3 * F.R := by
    refine (dist_triangle _ (F.swing δ F.step) _).trans ?_
    rw [F.dist_swing]; linarith [hx.step_rough]
  refine (l.upper τ _ y).trans ?_
  rw [← F.dist_swing (δ * g⁻¹), ← F.swing_mul, inv_mul_cancel_right]
  refine (add_le_add hy ((dist_triangle_right ..).trans (add_le_add d u))).trans ?_
  linarith [F.m_le]

variable [ControlLaw] [DigitPhase.Facts]

/-- On good arcs, use NearOptimal uniqueness. -/
lemma good (hy : 5 ≤ F.Y) (τ : ℍ) (g : SL(2, ℤ))
    {a : CompactRegion} (h : F.Near (g⁻¹ • τ) a) {x} (hx : F.NearOptimal a.1 x) :
    l.D τ (F.swing g x) ≤ 201 * F.loss := by
  obtain ⟨y,e,-,k⟩ := l.look _ _ (h.tile hy)
  refine (l.upper τ _ y).trans ?_
  rw [← F.dist_swing g⁻¹, ← F.swing_mul, inv_mul_cancel, F.swing_one]
  linarith [F.m_loss, (k a h).close hx a.2.1]

open Return

theorem transport (hr : F.Room 1) (hy : 5 ≤ F.Y)
    {S : Set SL(2, ℤ)} (cost : ∀ δ ∈ S, 2 * √(motionCost δ) ≤ F.R)
    {ε a b p} (r : TileReturn S F.H F.Y ε a b p)
    {x y} (hx : F.NearOptimal a.1 x) (hy' : F.NearOptimal b.1 y) :
    dist (p.run (fun g => F.swing g) x) y ≤ 500 * (F.loss + ε * F.R) := by
  let u := p.boundary (fun g => F.swing g) x
  have center : l.D (r.τ 0) y ≤ 201 * F.loss := by
    have h := l.good hy (r.τ 0) 1 (by rw [inv_one, one_smul]; exact r.center) hy'
    rwa [F.swing_one] at h
  have disk := l.disk r.τ r.hol u
  have q : CircleIntegralBound r.q ε := ⟨r.q.continuous, r.mean⟩
  have c : 0 ≤ 216 * F.R := by linarith [F.R₀]
  have bnd := (CircleIntegralBound.const (201 * F.loss)).add (q.mul c)
  suffices h : l.D (r.τ 0) (wCenter u) ≤ 201 * F.loss + 216 * F.R * ε by
    refine (l.lower (r.τ 0) (wCenter u) y).trans ((add_le_add h center).trans ?_)
    linarith only [F.loss₀, mul_nonneg F.R₀.le (eps_nonneg r)]
  refine disk.2.trans (bnd.smaller disk.1 ?_).le
  intro z
  rw [show u z = chord x (F.swing (p.g z) x) (p.a z) from rfl]
  rcases lt_or_ge (r.q z) (1/2) with h|h
  · obtain ⟨a1, near⟩ := r.good z h
    rw [a1, chord_one]
    exact (l.good hy _ _ near hx).trans
      (le_add_of_nonneg_right (mul_nonneg c (r.nonneg z)))
  refine (l.upper _ _ (F.swing (p.g z) x)).trans ?_
  obtain ⟨δ, hδ, tile⟩ := r.tile z
  have dist : dist (F.swing (p.g z) x) (chord x (F.swing (p.g z) x) (p.a z))
      ≤ 8 * r.q z := by
    by_cases one : p.a z = 1
    · rw [one, chord_one, dist_self]; linarith
    rw [dist_comm, dist_chord_right, dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ (p.a z).2.1)).trans
      ((F.nearOptimal_swing hr hx (p.g z)).trans (mul_le_mul_of_nonneg_left
        (F.kY.trans (r.smooth z one)) (by norm_num)))
  refine (add_le_add (l.poor _ δ (p.g z) (cost δ hδ) tile hx) dist).trans ?_
  linarith only [F.loss₀, mul_le_mul_of_nonneg_left h F.R₀.le,
    mul_le_mul_of_nonneg_right F.R₁ (r.nonneg z)]

end ThetaApproximation

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

theorem SingleReturn.of_estimates [StateSpace.Facts] [DigitPhase.Facts]
    (he : DiskExit.Elliptic) (hp : EllipticTwist.HasComparison) (hk : PhaseTest.CenterEstimate) : SingleReturn := by
  intro c hc S hs
  obtain ⟨B,hB⟩ := ThetaScale.lens_available he hp hk c hc
  obtain ⟨J,hJ⟩ := (hs.image (fun δ => 2 * √(motionCost δ))).bddAbove
  let C := max 500 (max B J)
  have t : 500 ≤ C := le_max_left ..
  refine ⟨C, by linarith, ?_⟩
  intro F hr
  have cb : B ≤ C := le_max_of_le_right (le_max_left ..)
  have cj : J ≤ C := le_max_of_le_right (le_max_right ..)
  have r := hr.mono (by linarith : 1 ≤ C)
  have y : 5 ≤ F.Y := (by linarith : 5 ≤ C).trans
    (hr.m.trans (F.m_le_k.trans F.kY))
  have cost (δ) (hδ : δ ∈ S) : 2 * √(motionCost δ) ≤ F.R :=
    (hJ ⟨δ,hδ,rfl⟩).trans (cj.trans (hr.m.trans F.m_le))
  obtain ⟨l⟩ := hB F (hr.mono cb)
  choose x hx using l.exists_nearOptimal y
  refine ⟨x, hx, ?_⟩
  intro ε a b p tile
  exact (l.transport r y cost tile (hx a) (hx b)).trans
    (mul_le_mul_of_nonneg_right t
      (add_nonneg F.loss₀.le (mul_nonneg (eps_nonneg tile) F.R₀.le)))
