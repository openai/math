module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.GeometricPeriods
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TaylorEvaluation
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card

/-! # Jet semantics for sections — proofs -/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric TopologicalSpace Filter Topology Matrix PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {U V : Type}

section spool

variable [Portage] (r : Roof p)

lemma isClear : Clear r.b := (Portage.clean r).clear

lemma spool_mem (x : r.T) (s : ℂ) : ∀ᶠ z in 𝓝 (0:ℂ), s*z ∈ (window r.b x).source :=
  (continuous_const.mul continuous_id).continuousAt.eventually
    ((window r.b x).open_source.eventually_mem (by simpa using (isClear r).zero x))

lemma spool_zero {α : Type} (x : r.T) (s : ℂ) (f : r.T → α) :
    spool r x s f 0 = f x := by
  rw [spool, mul_zero, (isClear r).center]

lemma ink_spool (x : r.T) (s : ℂ) (f : r.T → Matrix U V ℂ) :
    ink r x s f = expansion (spool r x s f) := by
  ext i j : 1
  refine ink_eq (f := fun z => window r.b x (s*z)) ?_
    ((spool_mem r x s).mono fun z h => (isClear r).add x h)
  have h : Tendsto (fun z => s*z) (𝓝 0) (𝓝 0) :=
    by simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul s
  simpa [Function.comp_def, (isClear r).center] using
    ((window r.b x).continuousAt ((isClear r).zero x)).tendsto.comp h

lemma ink_constantCoeff (x : r.T) (s : ℂ) (f : r.T → Matrix U V ℂ) :
    (ink r x s f).map constantCoeff = f x := by
  rw [ink_spool, expansion_constantCoeff, spool_zero]

lemma strip_eq (x : r.T) (s : ℂ) (m : ℕ) (f : r.T → Matrix U V ℂ) :
    strip r x s m f = peel m (spool r x s f) := by
  rw [strip, ink_spool, peel]

lemma slip_window (x y : r.T) {z : ℂ} (hz : z ∈ (window r.b y).source) :
    slip r x (window r.b y z) = slip r x y + z := by
  rw [slip, (isClear r).add y hz, slip]; ring

end spool

variable {r : Roof p} [Fintype U] [Fintype V] [DecidableEq V] {P : ℕ}
  {F : r.T → Matrix U V ℂ}

lemma Mast.analytic (h : Mast r P F) {x : r.T} {s z : ℂ}
    (hz : s*z ∈ (window r.b x).source) :
    AnalyticAt ℂ (spool r x s F) z := by
  refine OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mpr fun i j => ?_
  have hw : AnalyticAt ℂ (fun z => F (window r.b x z) i j) (s*z) :=
    holAt_iff_analyticAt.mp (((window r.b x).holAt_source hz _).mp (h.hol i j _))
  exact hw.comp (f := fun z => s*z) (analyticAt_const.mul analyticAt_id)

variable [Portage]

lemma Mast.af (h : Mast r P F) (x : r.T) (s : ℂ) :
    AnalyticAt ℂ (spool r x s F) 0 :=
  h.analytic (by simpa using (isClear r).zero x)

variable [DecidableEq U] {G : r.T → Matrix V U ℂ} {ρ : deck r.b → Matrix U U ℂ}

omit [Fintype U] [DecidableEq U] in
lemma spool_canvas_apply (r : Roof p) (x : r.T) (s : ℂ) (d : ℕ) (y : r.T) (t : ℂ)
    (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ)
    {z : ℂ} (hz : t*z ∈ (window r.b y).source) :
    spool r y t (canvas r x s d F G) z =
      spool r y t F z * dye d (ink r x s G) (slip r x y / s + t/s * z) := by
  rw [spool, canvas, slip_window _ _ _ hz, add_div, div_mul_eq_mul_div]
  rfl

namespace Rig

variable (h : Rig r ρ P F G)
include h

lemma analytic_canvas (x : r.T) (s : ℂ) (d : ℕ) (y : r.T) (t : ℂ)
    {z : ℂ} (hz : t*z ∈ (window r.b y).source) :
    AnalyticAt ℂ (spool r y t (canvas r x s d F G)) z := by
  have he : _ =ᶠ[𝓝 z] _ :=
    ((continuous_const.mul continuous_id).continuousAt.eventually
      ((window r.b y).open_source.eventually_mem hz)).mono fun _ hz =>
        spool_canvas_apply r x s d y t F G hz
  refine AnalyticAt.congr ?_ he.symm
  exact analytic_mul (h.mastF.analytic hz)
    ((analytic_dye _ _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))

lemma arrive (x : r.T) (s : ℂ) (d : ℕ) (y : r.T) (t : ℂ) (m : ℕ) :
    peel m (spool r y t (canvas r x s d F G)) = tack r x s d y t m F G := by
  rw [peel_congr ((spool_mem r y t).mono fun z hz =>
    spool_canvas_apply r x s d y t F G hz)]
  rw [peel_canvas_local _ _ _ _ _ (h.mastF.af y t), tack, ← ink_spool]

lemma ink_rightInv (x : r.T) (s : ℂ) :
    ink r x s F * ink r x s G = 1 := by
  rw [ink_spool, ink_spool, ← expansion_mul (h.mastF.af x s) (h.mastG.af x s)]
  simp only [spool, h.rightInv, expansion_const]
  simp

lemma tack_self (x : r.T) {s : ℂ} (hs : s ≠ 0) (d : ℕ) :
    tack r x s d x s d F G = 1 := by
  rw [tack, slip, sub_self, zero_div, div_self hs, weave_self _ (h.ink_rightInv ..)]

lemma ink_F_deck (γ : deck r.b) (x : r.T) (s : ℂ) :
    ink r (γ.val x) s F = (ρ γ).map C * ink r x s F := by
  rw [ink_spool, ink_spool, ← expansion_const,
    ← expansion_mul analyticAt_const (h.mastF.af x s)]
  apply expansion_congr
  filter_upwards [spool_mem r x s] with z hz
  simp only [spool, (isClear r).deck_eq γ x hz, h.equivF]

omit [DecidableEq V] in
lemma ink_G_deck (γ : deck r.b) (x : r.T) (s : ℂ) :
    ink r (γ.val x) s G * (ρ γ).map C = ink r x s G := by
  rw [ink_spool, ink_spool, ← expansion_const,
    ← expansion_mul (h.mastG.af _ s) analyticAt_const]
  apply expansion_congr
  filter_upwards [spool_mem r x s] with z hz
  simp only [spool, (isClear r).deck_eq γ x hz, h.equivG]

lemma deck_tack (γ γ' : deck r.b) (x s d y t m) :
    tack r (γ.val x) s d (γ'.val y) t m F G * (ρ γ ⊗ₖ 1) =
      (ρ γ' ⊗ₖ 1) * tack r x s d y t m F G := by
  simp only [tack, slip, deck_act]
  apply weave_intertwine _ _ _ _ _ _ 1 <;> simp [h.ink_G_deck, h.ink_F_deck]

lemma deck_step (γ γ' : deck r.b) (d m normed x y) :
    step r d m normed (γ.val x) (γ'.val y) F G * (ρ γ ⊗ₖ 1) =
      (ρ γ' ⊗ₖ 1) * step r d m normed x y F G := by
  simp only [step, deck_act]
  apply gate_intertwine _ _ _ _ _ 1 <;> simp [h.ink_G_deck, h.ink_F_deck]

end Rig

omit [Portage] in
lemma offsetStep_eq (r : Roof p) (normed : Bool) (x y : r.T)
    (hs : sizing r normed x y ≠ 0) :
    offsetStep r normed x y = slip r x y / sizing r normed x y := by
  cases normed
  · simp [sizing, offsetStep]
  · exact (div_self hs).symm

omit [Portage] in
lemma step_tack (d m normed x y) (hs : sizing r normed x y ≠ 0)
    (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ) :
    step r d m normed x y F G =
      onModes U (translateMat d m (-offsetStep r normed x y)) *
        tack r x (sizing r normed x y) d y (sizing r normed x y) m F G := by
  rw [tack, div_self hs, ← offsetStep_eq _ _ _ _ hs, ← gate_eq]
  rfl

lemma Rig.step_peel (h : Rig r ρ P F G) (d m normed x y) (hs : sizing r normed x y ≠ 0) :
    let s := sizing r normed x y
    step r d m normed x y F G =
      peel d (fun z => hor U m (z - offsetStep r normed x y) *
        peel m (spool r y s (canvas r x s d F G))) := by
  intro s
  rw [step_tack _ _ _ _ _ hs, h.arrive]
  simpa only [one_mul, turn_one, add_comm (-offsetStep ..), ← sub_eq_add_neg] using
    (peel_packet d (-offsetStep r normed x y) 1 (tack r x s d y s m F G)).symm

lemma Mast.jet_scale (h : Mast r P F) (x : r.T) (s a : ℂ) (d : ℕ) :
    jetMat d (ink r x (s*a) F) * onModes V (stretch d a) =
      onModes U (stretch d a) * jetMat d (ink r x s F) := by
  have e : spool r x (s*a) F = fun z => spool r x s F (a*z) := by
    ext z : 1
    rw [spool, spool, mul_assoc]
  rw [ink_spool, ink_spool, e, jetMat_scale (h.af x s)]

omit [Portage] in
lemma turn_scale (n d : ℕ) (δ s t : ℂ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    turn n d (δ / (s*a)) (t*b / (s*a)) * stretch d a =
      stretch n b * turn n d (δ / s) (t / s) := by
  unfold turn
  rw [Matrix.mul_assoc, translateMat_mul_stretch, ← Matrix.mul_assoc, stretch_mul,
    ← Matrix.mul_assoc (stretch _ b), stretch_mul,
    ← div_div, div_mul_cancel₀ _ ha, ← div_div, mul_div_cancel₀ _ ha,
    ← mul_div_assoc, mul_comm b t]

lemma Rig.tack_scale (h : Rig r ρ P F G) (x s d y t m) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    tack r x (s*a) d y (t*b) m F G * onModes U (stretch d a) =
      onModes U (stretch m b) * tack r x s d y t m F G := by
  simp only [tack, weave, Matrix.mul_assoc]
  rw [h.mastG.jet_scale, ← Matrix.mul_assoc (onModes V _), onModes_mul,
    turn_scale _ _ _ _ _ ha, ← onModes_mul, Matrix.mul_assoc (onModes V _),
    ← Matrix.mul_assoc, h.mastF.jet_scale, Matrix.mul_assoc]

omit [Portage] in
lemma stretch_inverse (U : Type) [Fintype U] [DecidableEq U] (d : ℕ) {s : ℂ} (hs : s ≠ 0) :
    onModes U (stretch d s) * onModes U (stretch d s⁻¹) = 1 ∧
    onModes U (stretch d s⁻¹) * onModes U (stretch d s) = 1 := by
  simp [onModes_mul, stretch_mul, hs, stretch_one, onModes_one]

lemma Rig.scaled (h : Rig r ρ P F G) (d m x y) (hs : slip r x y ≠ 0) :
    step r d m true x y F G =
      onModes U (stretch d (slip r x y)) * step r d m false x y F G *
      onModes U (stretch d (slip r x y)⁻¹) := by
  suffices h' : step r d m true x y F G * onModes U (stretch d (slip r x y)) =
      onModes U (stretch d (slip r x y)) * step r d m false x y F G by
    rw [← h', Matrix.mul_assoc, (stretch_inverse _ _ hs).1, Matrix.mul_one]
  have ht := h.tack_scale x 1 d y 1 m hs (slip r x y)
  rw [one_mul] at ht
  rw [step_tack _ _ true _ _ hs, step_tack _ _ false _ _ (by simp [sizing])]
  simp only [sizing, offsetStep, Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, onModes_mul,
    translateMat_mul_stretch, mul_neg_one, ← onModes_mul, Matrix.mul_assoc]

theorem Rig.onShore (h : Rig r ρ P F G) : OnShore r ρ F G where
  source x s := ⟨h.mastG.af x s, h.mastF.af x s⟩
  dye_eq d x s _ := by rw [dye, ink_spool, jetMat_eq_peel (h.mastG.af x s)]
  positive x s d y t :=
    h.analytic_canvas x s d y t (by simpa using (isClear r).zero y)
  start x _ hs d := (h.arrive ..).trans (h.tack_self x hs d)
  arrive := h.arrive
  step_eq := h.step_peel
  deck_tack := h.deck_tack
  deck_step := h.deck_step
  scaled := h.scaled

theorem GeometricPeriods.of_prerequisites : GeometricPeriods where
  ink_eq := ink_spool
  semantics := Rig.onShore
  inverse := stretch_inverse
  anchor := fun r x =>
    let c := isClear r
    ⟨c.zero x, c.source x, c.center x, fun _ hz => c.add x hz⟩
  peel_scale := fun hf _ t => Lift.peel_scale hf t

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
