module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tracking
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.NumberTheory.Transcendence.Shared.TuneRoot

/-!
# Tuning scripts

We tune arithmetic knobs for scripted plays to match the blueprint
at high. Integrality and archimedean bounds come from the usual
tuning lemma; cost is low due to degree bounds on the knobs.
We tune so as to preserve legality after every embedding. For the
filtered operations this is by projecting (in Weyl coordinates).
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L}
local notation "𝕡" => Poly L
local notation "𝕢" => ArithPoly L

open Clock
open Real (exp)

local notation "inc" => algebraMap qbar ℂ

/-- Tune one polynomial coefficientwise by algebraic integers. -/
theorem tune_poly {V : Type} (x : MvPolynomial V ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : MvPolynomial V qbar, y ∈ ints V ∧
      ‖map inc y - x‖ ≤ x.support.card * ε ∧
      (∀ σ : qbar →+* ℂ, ‖map σ y‖ ≤ ‖x‖ + x.support.card * 2) ∧
      (x = 0 → y = 0) := by
  classical
  choose f he hi hb using fun d ↦ tuneRoot (coeff d x) hε
  refine ⟨∑ d ∈ x.support, monomial d (f d), sum_mem ?_, ?_, ?_, ?_⟩
  · intro d _
    apply mem_ints.mpr
    intro a
    rw [coeff_monomial_apply]
    split
    · exact hi d
    · exact isIntegral_zero
  · rw [map_sum]
    conv_lhs => arg 1; rhs; rw [x.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial, ← map_sub, norm_monomial]
    exact he d
  · intro σ
    rw [map_sum]
    refine (norm_sum_le ..).trans ?_
    rw [norm_eq_sum x, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial, norm_monomial]
    exact hb d σ
  · rintro rfl
    simp

def sparse (p : Pace L) : Prop :=
  ∀ x : 𝕡, x.totalDegree ≤ 2*p.N → (x.support.card : ℝ) ≤ exp p.light

theorem eventually_sparse (L : ℕ) :
    ∀ᶠ p in fast L, sparse p := by
  filter_upwards [((((Sublight.const 2).mul (N_sublight L)).add (Sublight.const 1)).pow
    (Fintype.card (Vars L))).bound_one] with p hp x hx
  refine le_trans ?_ hp
  exact_mod_cast (x.card_support_le.trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hx) _))

section
variable {U V : Type} [Fintype U] [Fintype V]

structure Tunable (p : Pace L) (B : Matrix U V 𝕡) : Prop where
  small : ‖B‖ ≤ exp (3*p.light)
  deg : ∀ i j, (B i j).totalDegree ≤ 2*p.N
  width : (Fintype.card V : ℝ) ≤ exp p.light

namespace Tunable
variable {B : Matrix U V (Poly L)}

theorem approx (hb : Tunable p B) (hp : sparse p) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Matrix U V 𝕢, Budget (5*p.light) 1 A ∧
      ‖A.map (map inc) - B‖ ≤ ε ∧ (∀ i j, B i j = 0 → A i j = 0) := by
  let δ := ε / exp p.light / exp p.light
  have hd : 0 < δ := by unfold δ; positivity
  choose a hi he hs hz using fun i j ↦ tune_poly (B i j) hd
  have hl := p.light_ge_one
  refine ⟨Matrix.of a, ⟨Den.one.mono (by positivity), clears_one.mpr hi, ?_⟩, ?_, hz⟩
  · intro τ
    refine (Matrix.opNorm_le_iff (by positivity)).mpr (fun i ↦ ?_)
    have h (j) : ‖map τ (a i j)‖ ≤ ‖B i j‖ + exp p.light * 2 := by
      refine (hs i j τ).trans ?_
      gcongr
      exact hp _ (hb.deg i j)
    refine (Finset.sum_le_sum (fun j _ ↦ h j)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (add_le_add ((B.row_le_opNorm i).trans hb.small)
      (mul_le_mul_of_nonneg_right hb.width (by positivity))).trans ?_
    rw [← mul_assoc, ← Real.exp_add, show 5*p.light = 3*p.light + 2*p.light by ring,
      Real.exp_add (3*p.light)]
    have hu : 3 ≤ exp (2*p.light) := by linarith [Real.add_one_le_exp (2*p.light)]
    linarith only [Real.exp_le_exp.mpr (show p.light + p.light ≤ 3*p.light by linarith),
      mul_le_mul_of_nonneg_left hu (Real.exp_pos (3*p.light)).le]
  · refine (Matrix.opNorm_le_card (c := exp p.light * δ) (by positivity)
      (fun i j ↦ (he i j).trans (mul_le_mul_of_nonneg_right (hp _ (hb.deg i j)) hd.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right hb.width (by positivity)).trans ?_
    unfold δ
    exact le_of_eq (by field_simp)

theorem tune (hb : Tunable p B) (hp : sparse p) :
    ∃ A, TracksAt p inc (knob p) 1 A B ∧ (∀ i j, B i j = 0 → A i j = 0) := by
  have hl := p.light_ge_one
  obtain ⟨A,h,e,z⟩ := hb.approx hp (ε := gateError p) (Real.exp_pos _)
  exact ⟨A, (.mono (.fromBudget h (by positivity) e) (by unfold knob; linarith)), z⟩

theorem light (h : ‖B‖ ≤ exp p.light) (hd : ∀ i j, (B i j).totalDegree ≤ p.N)
    (hw : (Fintype.card V : ℝ) ≤ exp p.light) : Tunable p B :=
  ⟨h.trans (Real.exp_le_exp.mpr (by linarith only [p.light_pos])),
    fun i j ↦ (hd i j).trans (by omega), hw⟩

theorem constant {B : Matrix U V ℂ} (h : ‖B‖ ≤ exp p.light)
    (hw : (Fintype.card V : ℝ) ≤ exp p.light) :
    Tunable p (B.map C) :=
  light ((B.opNorm_map_le _ (fun x ↦ (norm_C x).le)).trans h) (by simp) hw

end Tunable
end

section
variable {Y : Type} [Fintype Y] {a b : StageClock L Y} {q : Samples L → ℕ}

theorem clears_project {F : Matrix b.Idx a.Idx 𝕢} (h : Clears 1 F) (q : Samples L → ℕ) :
    Clears 1 (project q F) := by
  let S := ints (Vars L)
  let G : Matrix b.Idx a.Idx S := Matrix.of fun i j ↦ ⟨F i j, clears_one.mp h i j⟩
  change Clears 1 (project q (G.map S.subtype))
  rw [project_map]
  exact clears_one.mpr (fun i j ↦ (project q G i j).property)

theorem Tunable.filtered {B : Matrix b.Idx a.Idx 𝕡}
    (hb : Tunable p B) (hp : sparse p) (hc : projectCost a b ≤ exp p.light)
    (hf : Filtered q B) :
    ∃ A, TracksAt p inc (knob p) 1 A B ∧
      ∀ σ : qbar →+* ℂ, Filtered q (A.map (map σ)) := by
  obtain ⟨F, hF, he, -⟩ := hb.approx hp (ε := gateError p / exp p.light)
    (by unfold gateError; positivity)
  have hl := p.light_ge_one
  have hfg : Budget (p.light + 5*p.light) 1 (project q F) := by
    refine ⟨Den.one.mono (by positivity), clears_project hF.clears q, fun σ ↦ ?_⟩
    rw [← project_map, Real.exp_add]
    exact (norm_project ..).trans (mul_le_mul hc (hF.house σ) (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨project q F, .mono (.fromBudget hfg (by positivity) ?_)
    (by unfold knob; linarith), fun σ ↦ ?_⟩
  · rw [← project_map, ← hf.project_eq, ← project_sub]
    refine (norm_project ..).trans
      ((mul_le_mul hc he (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  · rw [← project_map]
    exact filtered_project ..

end

theorem LightMask.overhead {Y : Type} [Fintype Y] {k : Pace L → StageClock L Y}
    (h : LightMask k) :
    Sublight (fun p ↦ (k p).overhead) :=
  h.card.mul (Sublight.const_pow h 2)

theorem LightMask.projectCost {Y : Type} [Fintype Y] {a b : Pace L → StageClock L Y}
    (ha : LightMask a) (hb : LightMask b) :
    Sublight (fun p ↦ Clock.projectCost (a p) (b p)) :=
  ha.card.mul (hb.card.mul ((hb.overhead.mul ha.overhead).mul ha.overhead))
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}
local notation "𝔹" => Call t p Y s
local notation "Sₐ" => Script t p Y s 𝕢
local notation "S𝒸" => Script t p Y s 𝕡

variable {hi : Matrix n n ℂ}

namespace Script

structure TunableScript (B : S𝒸) : Prop where
  send : Tunable p B.send
  read : Tunable p B.read
  pre x : Tunable p (B.pre x)
  exit x : Tunable p (B.exit x)
  follow j b : Tunable p (B.follow j b)
  act b x : Tunable p (B.act b x)

theorem TunableScript.tune {B : S𝒸} {E : Exchange t p Y e s hi} (hb : B.TunableScript)
    (hl : B.Legal E) (hp : sparse p) (hc : projectCost (aMask p Y) (cMask p Y) ≤ exp p.light) :
    ∃ A : Sₐ, Runs inc A B ∧ ∀ σ, (A.atPlace σ).Legal E := by
  obtain ⟨a, ha, -⟩ := hb.send.tune hp
  obtain ⟨b, hb', -⟩ := hb.read.tune hp
  choose c hc' _ using fun x ↦ (hb.pre x).tune hp
  choose d hd _ using fun x ↦ (hb.exit x).tune hp
  choose f hf hf' using fun j u ↦ (hb.follow j u).tune hp
  choose g hg hg' using fun u x ↦ (hb.act u x).filtered hp hc (hl.filtered ..)
  refine ⟨⟨a, b, c, d, f, g⟩, ⟨ha, hb', hc', hd, hf, hg⟩,
    fun σ ↦ ⟨fun u x ↦ hg' u x σ, fun j u i k h ↦ hl.routed j u ?_⟩⟩
  intro he
  apply h
  change map σ (f j u i k) = _
  rw [hf' _ _ _ _ he, map_zero]

end Script

section
variable {U V W : Type} [Fintype V]

theorem op_mul [Fintype U] [Fintype W] {A : Matrix U V 𝕡} {B : Matrix V W 𝕡}
    {a b : ℝ} (ha : ‖A‖ ≤ exp a) (hb : ‖B‖ ≤ exp b) :
    ‖A * B‖ ≤ exp (a + b) := by
  rw [Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) (Real.exp_pos _).le)

theorem degree_mul {A : Matrix U V 𝕡} {B : Matrix V W 𝕡} {a b : ℕ}
    (ha : ∀ i j, (A i j).totalDegree ≤ a) (hb : ∀ i j, (B i j).totalDegree ≤ b) (i j) :
    ((A * B) i j).totalDegree ≤ a + b :=
  (totalDegree_finsetSum ..).trans (Finset.sup_le (fun k _ ↦
    (totalDegree_mul ..).trans (add_le_add (ha i k) (hb k j))))

end

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

theorem tunable_coat {G : StageGauge L Y}
    (ha : GaugeBound p (aMask p Y) G) (hc : GaugeBound p (cMask p Y) G)
    (hk : (aMask p Y).overhead ≤ exp p.light)
    (hw : (Fintype.card (K₀ p Y) : ℝ) ≤ exp p.light) :
    Tunable p (h.coat o d G) := by
  refine ⟨?_, ?_, hw⟩
  · rw [show 3*p.light = p.light + p.light + p.light by ring]
    exact op_mul (op_mul hc.norm_g ((norm_weyl ..).trans hk)) ha.norm_back
  · rw [show 2*p.N = (p.N + 0) + p.N by omega]
    refine degree_mul (degree_mul hc.deg_g ?_) ha.deg_back
    intro i j
    rw [knee, ← weyl_map _ _ (C (R := ℂ)), Matrix.map_apply, totalDegree_C]

end Room

theorem eventually_swing (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) (hi : Matrix n n ℂ) :
    ∀ᶠ p in fast L, ∀ (h : Room p s) o (d : SlowOps p Y),
      ‖h.swing e hi o d‖ ≤ exp (2*p.light) := by
  filter_upwards [(light_aMask L Y).overhead.bound_one, eventually_all.mpr
    (fun ω : Offsets L s ↦ ((light_aMask L Y).shift (jog e hi ω)).bound_one)]
    with p hk hj h o d
  rw [Room.swing, two_mul]
  exact op_mul ((norm_weyl ..).trans hk) (hj _)

theorem Exchange.norm_order (E : Exchange t p Y e s hi) (b : 𝔹) :
    ‖E.order b‖ ≤ 1 :=
  t.norm_order _ (E.scored b)

theorem Tiles.sublight_deck (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Deck p) : ℝ)) := by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Tracks L)))).congr
    fun p ↦ by simp [Deck]

theorem eventually_tune (Y : Type) [Fintype Y] [DecidableEq Y] (t : Tiles)
    (e : n ↪ Lane L) (s : ℕ) (hi : Matrix n n ℂ) :
    ∀ᶠ p in fast L, ∀ (h : Room p s) (E : Exchange t p Y e s hi) (ξ : ℂ), ‖ξ‖ = 1 →
      ∃ S, Runs inc S (E.blueprint h ξ) ∧ ∀ σ, (S.atPlace σ).Legal E := by
  have ha := light_aMask L Y
  have hc := light_cMask L Y
  filter_upwards [eventually_sparse L, (ha.projectCost hc).bound_one,
    ha.card.bound_one, hc.card.bound_one, ha.overhead.bound_one,
    (t.sublight_deck L).bound_one, (Sublight.const (Fintype.card (t.Code L))).bound_one,
    (Sublight.const (Fintype.card (t.Tracks L))).bound_one, t.code_light L]
    with p hp hc wa wc hk wd ws wr hl h E ξ hξ
  refine Script.TunableScript.tune ?_ (E.legal h ξ) hp hc
  obtain ⟨hs, hr⟩ := hl ξ hξ
  refine ⟨.constant hs ws, .constant hr wr,
    fun x ↦ .light (E.boundsA x).norm_g (E.boundsA x).deg_g wa,
    fun x ↦ .light (E.boundsC x).norm_back (E.boundsC x).deg_back wc,
    fun j b ↦ .constant ?_ wd,
    fun b x ↦ h.tunable_coat _ _ (E.boundsA x) (E.boundsC x) hk wa⟩
  refine (t.norm_post _ (E.fault.trans ?_) (E.norm_order b)).trans (Real.one_le_exp p.light_pos.le)
  simp

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
