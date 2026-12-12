module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Game
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Precise

/-!
# Script arithmetic budgets and precision

Tracking ideal behavior at arbitrary places through arithmetic plays.
We combine height and precision budgets. If each knob is tracked,
then so is the whole play; we only need this once for each witness
view.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L} {σ : qbar →+* ℂ}
local notation "𝕡" => Poly L
local notation "𝕢" => ArithPoly L

def digits (p : Pace L) : ℝ := (m L : ℝ) ^ 30 * p.N

section
variable {U V W X : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype X]

/-- Tracking: arithmetic height and precision at one view. -/
structure TracksAt (p : Pace L) (σ : qbar →+* ℂ) (h : ℝ) (d : qbar)
    (A : Matrix U V 𝕢) (B : Matrix U V 𝕡) : Prop where
  budget : Budget h d A
  precise : Matrix.Precise (digits p) h (A.map (map σ)) B

namespace TracksAt
variable {A : Matrix U V (ArithPoly L)} {B : Matrix U V (Poly L)}
  {h h' : ℝ} {d d' : qbar}

theorem exactView (ha : Budget h d A) :
    TracksAt p σ h d A (A.map (map σ)) :=
  ⟨ha, .refl (ha.house σ)⟩

theorem fromBudget (ha : Budget h d A) (hh : 0 ≤ h)
    (he : ‖A.map (map σ) - B‖ ≤ gateError p) :
    TracksAt p σ (h + 2) d A B := by
  refine ⟨ha.mono (by linarith), .of_error (by unfold digits; positivity) (ha.house σ)
    (he.trans (Real.exp_le_exp.mpr ?_))⟩
  unfold digits; linarith

theorem mono (ha : TracksAt p σ h d A B) (hh : h ≤ h') :
    TracksAt p σ h' d A B := ⟨ha.budget.mono hh, ha.precise.mono hh⟩

theorem one [DecidableEq U] :
    TracksAt p σ 0 1 (1 : Matrix U U 𝕢) 1 := by
  refine ⟨.one, ?_⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact .one

theorem mul {A' : Matrix V W 𝕢} {B' : Matrix V W 𝕡}
    (ha : TracksAt p σ h d A B) (ha' : TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A * A') (B * B') := by
  refine ⟨ha.budget.mul ha'.budget, ?_⟩
  rw [Matrix.map_mul]
  exact ha.precise.mul ha'.precise

theorem kr {A' : Matrix W X 𝕢} {B' : Matrix W X 𝕡}
    (ha : TracksAt p σ h d A B) (ha' : TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A ⊗ₖ A') (B ⊗ₖ B') := by
  refine ⟨ha.budget.kronecker ha'.budget, ?_⟩
  rw [mapMat_kronecker]
  exact ha.precise.kronecker ha'.precise

theorem sub (ha : TracksAt p σ h d A B) (u : W → U) {v : X → V} (hv : Function.Injective v) :
    TracksAt p σ h d (A.submatrix u v) (B.submatrix u v) :=
  ⟨ha.budget.submatrix u hv, ha.precise.submatrix u hv⟩

theorem diag [DecidableEq W] {A : W → Matrix U V 𝕢} {B : W → Matrix U V 𝕡}
    (hh : 0 ≤ h) (ha : ∀ i, TracksAt p σ h 1 (A i) (B i)) :
    TracksAt p σ h 1 (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) := by
  refine ⟨.blockDiagonal (Den.one.mono hh) (fun i ↦ (ha i).budget), ?_⟩
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact .blockDiagonal fun i ↦ (ha i).precise

theorem sum {A : W → Matrix U V 𝕢} {B : W → Matrix U V 𝕡}
    (ha : ∀ i, TracksAt p σ h d (A i) (B i)) (hd : Den h' d)
    (hw : (Fintype.card W : ℝ) * Real.exp h ≤ Real.exp h') :
    TracksAt p σ h' d (∑ i, A i) (∑ i, B i) := by
  refine ⟨.sum hd (fun i _ ↦ (ha i).budget) (by simpa), ?_⟩
  rw [mapMat_sum]
  refine .sum (f := fun _ ↦ h) (fun i _ ↦ (ha i).precise) ?_
  simpa

end TracksAt
end
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}
local notation "GIdx" => t.GateIdx p Y
local notation "𝔹" => Call t p Y s
local notation "Sₐ" => Script t p Y s 𝕢
local notation "S𝒸" => Script t p Y s 𝕡


/-- Fixed tolls and overhead are affordable. -/
structure FeeOK (p : Pace L) (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) : Prop where
  toll (ω : Offsets L s) : ‖Bridge.toll ℂ p Y e ω‖ ≤ Real.exp p.light
  rep : (Fintype.card (Rep L) : ℝ) ≤ Real.exp p.light

theorem eventually_fee (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) :
    ∀ᶠ p in fast L, FeeOK p Y e s := by
  filter_upwards [eventually_all.mpr (fun ω : Offsets L s ↦
    ((light_aMask L Y).shift (slip (R := ℂ) e ω)).bound_one),
    (Sublight.const (Fintype.card (Rep L))).bound_one] with p ht hc
  exact ⟨ht, hc⟩

omit [DecidableEq Y] in
theorem FeeOK.tracks (h : FeeOK p Y e s) (ω : Offsets L s) :
    TracksAt p σ p.light 1 (Bridge.toll qbar p Y e ω) (Bridge.toll ℂ p Y e ω) := by
  rw [← toll_map _ _ _ _ σ]
  refine .exactView ⟨Den.one.mono p.light_pos.le, clears_one.mpr ?_, fun τ ↦ ?_⟩
  · rw [← toll_map _ _ _ _ (Int.castRingHom qbar)]
    intro i j
    apply mem_ints.mpr
    intro a
    rw [Matrix.map_apply, coeff_map_apply]
    exact isIntegral_algebraMap
  · rw [toll_map]
    exact h.toll ω

open TracksAt

theorem tracks_twist (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [DecidableEq Y] (j : Rep L) :
    TracksAt p σ 0 1 (twist t p Y j 𝕢) (twist t p Y j 𝕡) := by
  have h : TracksAt p σ (0 + (0 + 0)) (1 * (1 * 1))
      (twist t p Y j 𝕢) (twist t p Y j 𝕡) :=
    one.kr (((one.sub _ (t.swap p).injective).kr one).sub _ (t.layer p j).injective)
  simpa using h

omit [DecidableEq Y] in
theorem tracks_play {A : Matrix GIdx GIdx 𝕢} {B : Matrix GIdx GIdx 𝕡} {h d}
    (ha : TracksAt p σ h d A B) (j : Rep L) :
    TracksAt p σ h d (play j A) (play j B) := by
  rw [← add_zero h, ← mul_one d]
  exact (ha.kr one).sub _ (activeSplit j).injective

def knob (p : Pace L) := 10 * p.light

theorem knob_nonneg (p : Pace L) : 0 ≤ knob p :=
  mul_nonneg (by norm_num) p.light_pos.le

structure Runs (σ : qbar →+* ℂ) (S : Sₐ) (T : S𝒸) : Prop where
  send : TracksAt p σ (knob p) 1 S.send T.send
  read : TracksAt p σ (knob p) 1 S.read T.read
  pre x : TracksAt p σ (knob p) 1 (S.pre x) (T.pre x)
  exit x : TracksAt p σ (knob p) 1 (S.exit x) (T.exit x)
  follow j b : TracksAt p σ (knob p) 1 (S.follow j b) (T.follow j b)
  act b x : TracksAt p σ (knob p) 1 (S.act b x) (T.act b x)

def Script.atPlace (S : Sₐ) (σ : qbar →+* ℂ) : S𝒸 where
  send := S.send.map (MvPolynomial.map σ)
  read := S.read.map (MvPolynomial.map σ)
  pre x := (S.pre x).map (MvPolynomial.map σ)
  exit x := (S.exit x).map (MvPolynomial.map σ)
  follow j b := (S.follow j b).map (MvPolynomial.map σ)
  act b x := (S.act b x).map (MvPolynomial.map σ)

namespace Runs

variable {S : Script t p Y s (ArithPoly L)} {T : Script t p Y s (Poly L)}

omit [DecidableEq Y] in
theorem place (H : Runs σ S T) (τ : qbar →+* ℂ) : Runs τ S (S.atPlace τ) where
  send := .exactView H.send.budget
  read := .exactView H.read.budget
  pre x := .exactView (H.pre x).budget
  exit x := .exactView (H.exit x).budget
  follow j b := .exactView (H.follow j b).budget
  act b x := .exactView (H.act b x).budget

theorem feed (H : Runs σ S T) : TracksAt p σ (knob p) 1 S.feed T.feed := by
  rw [show knob p = 0 + (0 + knob p) by simp, show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.send)

theorem drain (H : Runs σ S T) : TracksAt p σ (knob p) 1 S.drain T.drain := by
  rw [show knob p = 0 + (0 + knob p) by simp, show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.read)

theorem playOne (H : Runs σ S T) (hfee : FeeOK p Y e s)
    {A : Matrix GIdx GIdx 𝕢} {B : Matrix GIdx GIdx 𝕡} {h d}
    (ha : TracksAt p σ h d A B) (j : Rep L) (b : 𝔹) :
    TracksAt p σ (h + 61 * p.light) d (S.playOne e A j b) (T.playOne e B j b) := by
  rw [show h + 61 * p.light =
      (knob p + 0 + knob p) + ((knob p + (p.light + knob p)) + h) + knob p + knob p by
      unfold knob; ring,
    show d = (1*1*1) * ((1*(1*1))*d) * 1 * 1 by simp]
  refine .mul (.mul (.mul ?_ (.mul ?_ (tracks_play ha j))) ?_) H.feed
  · exact .mul (H.drain.mul (tracks_twist ..)) (.diag (knob_nonneg p) (fun _ ↦ H.exit _))
  · exact .mul (.diag (knob_nonneg p) (fun _ ↦ H.act ..))
      ((hfee.tracks _).kr (H.follow ..))
  · exact .diag (knob_nonneg p) (fun _ ↦ H.pre _)

end Runs

def tally (p : Pace L) := gateBudget p + 100 * p.light

theorem Runs.playAll {S : Sₐ} {T : S𝒸}
    (H : Runs σ S T) (hfee : FeeOK p Y e s)
    {A : Matrix GIdx GIdx 𝕢} {B : Matrix GIdx GIdx 𝕡} {d}
    (ha : Budget (gateBudget p) d A) (he : ‖A.map (map σ) - B‖ ≤ gateError p)
    (b : 𝔹) :
    TracksAt p σ (tally p) d (S.playAll e A b) (T.playAll e B b) := by
  have h0 : 0 ≤ gateBudget p := by unfold gateBudget; positivity
  refine .sum (fun j ↦ H.playOne hfee (.fromBudget ha h0 he) j b)
    (ha.den.mono ?_) ?_
  · unfold tally; linarith only [p.light_ge_one]
  · refine (mul_le_mul_of_nonneg_right hfee.rep (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, tally]
    linarith only [p.light_ge_one]

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
