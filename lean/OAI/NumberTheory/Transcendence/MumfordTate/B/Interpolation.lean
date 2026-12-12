module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Program
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Wires
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Exact interpolation through arithmetic packets

Both grids are related to one fixed raw gate. The latter admits
small-height transfer by RCost, once the cusp bounds are checked.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

namespace Plan
open PolyAction Compiler MatrixApprox L Curves
open scoped Kronecker PowerSeries

variable {T F U Sh I : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T] [Fintype Sh] [DecidableEq Sh]
  [Fintype I]
  (P : Plan T F U) (k m : ℕ) (b : T → ℚ)
  (s : Station T F Sh I ℂ⟦X⟧)
  (t : Tape ℂ)

/-- Tape gate with arbitrary widths in ε. -/
def gate (w : ℕ → ℕ) (a : ℕ → ℂ) :
    Cable m Sh (P.row k w P.len) (Mem T F k P.len) (P.row k w 0) (Mem T F k 0) :=
  t.gate m P.len (P.steps k w b (algebraMap ℚ _) s (PowerSeries.C ∘ a))

abbrev bulk (Sh : Type) (k m i : ℕ) :=
  Wire m Sh (P.row k (P.flat k) i)

/-- Main packet. -/
abbrev raw : Family (P.bulk Sh k m P.len) (Mem T F k P.len)
    (P.bulk Sh k m 0) (Mem T F k 0) :=
  P.gate k m b s t (P.flat k)

/-- Arithmetic program for RCost supply. -/
abbrev supply (q : Station T F Sh I ℚ⟦X⟧) :=
  P.pieces k (P.flat k) b (algebraMap ℚ _) q

lemma supply_raw (q : Station T F Sh I ℚ⟦X⟧) :
    (fun a => t.gate m P.len (RCost.stations (P.supply k b q) a)) =
      P.raw k m b (q.change (algebraMap ℚ ℂ)) t := by
  funext a
  unfold raw gate
  apply congrArg
  funext i
  rw [steps_sum, RCost.stations]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [supply, map_pieces (κ := algebraMap ℚ _), Function.comp_apply, ← map_pow]
  exact Matrix.ext fun _ _ => PowerSeries.smul_eq_C_mul ..

/-- State labels in the convoy of grid gates. -/
abbrev Platform (F U : Type) (k g i : ℕ) :=
  Grid U g × Mon F (width k i)

/-- Grid gates for a fixed tape. -/
def platformGate (g : ℕ) (σ : ℂ) (a : ℕ → ℂ) :
    Cable m Sh (Platform F U k g P.len) (Mem T F k P.len)
      (Platform F U k g 0) (Mem T F k 0) :=
  convoy fun j => s.gate (P.W.grid g b σ j) P.script a k t m

abbrev toGrid (w : ℕ → ℕ) (g : ℕ) (σ : ℂ) (i : ℕ) :
    Matrix (Platform F U k g i) (P.row k w i) ℂ :=
  gridEval U _ (w i) (P.low k i) g σ

section
variable (a : ℕ → ℂ)

lemma flow_low :
    Flow (P.switch ℂ k (P.flat k) (P.low k) P.len)
      (P.switch ℂ k (P.flat k) (P.low k) 0)
      (P.gate k m b s t (P.low k) a) (P.raw k m b s t a) := by
  apply Flow.gate
  intro i hi y x
  rw [map_switch, map_switch]
  exact low_through _ _ _ _ _ _ hi _ _

lemma flow_high :
    Flow (P.switch ℂ k (P.flat k) (P.high k) P.len)
      (P.switch ℂ k (P.flat k) (P.high k) 0)
      (P.gate k m b s t (P.high k) a) (P.raw k m b s t a) := by
  apply Flow.gate
  intro i hi y x
  rw [map_switch, map_switch]
  exact high_through _ _ _ _ _ _ hi _ _

lemma flow_platform (w : ℕ → ℕ)
    (hw : ∀ i, 4 * width k i * P.W.r + w i ≤ w (i+1))
    (g : ℕ) (σ : ℂ) :
    Flow (P.toGrid k w g σ P.len) (P.toGrid k w g σ 0)
      (P.gate k m b s t w a) (P.platformGate k m b s t g σ a) := by
  unfold platformGate
  refine flow_convoy fun j => ?_
  let u (r) : ℂ := ↑(j.2 r).val
  let ε := σ * j.1.val
  refine Flow.gate (J := fun i => Mon F (width k i)) (I := P.row k w) (M := Mem T F k) t P.len
    (fun i => endCap _ (w i) (P.low k i) u ε) _ _ ?_
  intro i hi y x
  have e : PowerSeries.C ∘ P.W.grid g b σ j =
      P.W.z b (algebraMap ℚ _) (PowerSeries.C ∘ u) (PowerSeries.C ε) :=
    funext fun _ => P.W.map_z b PowerSeries.C (algebraMap ℚ _) _ u ε _
  rw [map_endCap, map_endCap, Station.program, e]
  exact P.cap_through _ _ _ _ _ _ _ _ hi (hw i) _ _

end

open Tensor.Sensor

lemma hot {l c fee : ℝ} {n : ℕ} {game : Game l c} {σ : ℂ} (hne : σ ≠ 0)
    (h : Hot game n fee (P.platformGate k m b s t k σ)) :
    Hot game n fee (P.raw k m b s t) := by
  obtain ⟨E,hE⟩ : ∃ E : Matrix (P.row k (P.low k) 0) (Platform F U k k 0) ℂ,
       P.toGrid k (P.low k) k σ 0 * E = 1 :=
    gridEval_right hne
      (Nat.le_mul_of_pos_left _ P.boost_pos)
      (Nat.mul_le_mul_right _ (by unfold boost; omega))
  refine h.pull_exact fun a => ⟨_,_, Flow.extract
    (P.flow_low k m b s t a)
    (P.flow_platform k m b s t a (P.low k) (fun _ => P.low_fits) k σ)
    (P.switch_split _ _ _ _ (P.low_le le_rfl)) hE⟩

/-- Larger platform, used only with spacing 1. -/
abbrev band (i : ℕ) := Platform F U k (P.fence k) i

open Fintype Filter

/-- Cost condition on the widths (fixed before m). -/
structure Room (copies : ℕ) : Prop where
  size (i) : i ≤ P.len →
    m * (card (P.row k (P.flat k) i) : ℝ) ≤ Real.exp m
  wide (i) : i ≤ P.len →
    m * (copies * (card (P.band k i) : ℝ)) ≤ Real.exp m
  out : ∃ A : Matrix (P.row k (P.high k) P.len) (P.band k P.len) ℂ,
      A * P.toGrid k (P.high k) (P.fence k) 1 P.len = 1 ∧
      MatSmall m (P.switch ℂ k (P.flat k) (P.high k) P.len * A)
  inp : MatSmall m (P.toGrid k (P.high k) (P.fence k) 1 0 *
    P.switch ℂ k (P.high k) (P.flat k) 0)

private lemma eventual_small {Y Z : Type} [Finite Y] [Finite Z] (A : Matrix Y Z ℂ) :
    ∀ᶠ m : ℕ in atTop, MatSmall m A :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)

omit [Fintype T] [DecidableEq T] in
lemma room (hk : 0 < k) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, P.Room k m n := by
  obtain ⟨A,hA⟩ : ∃ A : Matrix (P.row k (P.high k) P.len) (P.band k P.len) ℂ,
      A * P.toGrid k (P.high k) (P.fence k) 1 P.len = 1 :=
    gridEval_left one_ne_zero (P.high_le le_rfl) (P.low_lt hk le_rfl)
  have h (v : ℕ → ℝ) : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Set.Iic P.len,
      m * v i ≤ Real.exp m := by
    refine (Set.finite_Iic _).eventually_all.mpr fun i _ => ?_
    filter_upwards [((Real.tendsto_exp_div_pow_atTop 1).comp tendsto_natCast_atTop_atTop)
      |>.eventually (eventually_ge_atTop (v i)), eventually_gt_atTop 0] with m hm hp
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < m)]
    simpa using hm
  filter_upwards [
    h (fun i => card (P.row k (P.flat k) i)),
    h (fun i => n * (card (P.band k i) : ℝ)),
    eventual_small (P.switch ℂ k (P.flat k) (P.high k) P.len * A),
    eventual_small (P.toGrid k (P.high k) (P.fence k) 1 0 *
      P.switch ℂ k (P.high k) (P.flat k) 0)] with m h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,⟨_,hA,h₃⟩,h₄⟩

variable {H : ℝ}

omit [DecidableEq Sh] in
private lemma wire_log {Z : Type} [Fintype Z] (hH : 0 ≤ H)
    (hS : card Sh ≤ Real.exp (H * m)) {n : ℕ}
    (hZ : m * (n * (card Z : ℝ)) ≤ Real.exp m) :
    Real.log (n * (card (Wire m Sh Z) : ℝ)) ≤ (1+H)*m := by
  rcases (show 0 ≤ n * (card (Wire m Sh Z) : ℝ) by positivity).eq_or_lt with hz | hp
  · rw [← hz, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp hp, add_mul, one_mul, Real.exp_add]
  unfold Wire
  rw [card_prod, card_prod, card_fin, Nat.cast_mul, Nat.cast_mul]
  apply le_trans _ (mul_le_mul hZ hS (by positivity) (Real.exp_pos _).le)
  exact (by ring : _ = _).le

/-- Witness a conflict on the main packet using two grid gate estimates. -/
theorem facing
    (hH : 0 ≤ H)
    (hS : card Sh ≤ Real.exp (H * m))
    (G : Matrix (Fin m × Sh) (Fin m × Sh) ℂ)
    {l c fee prec : ℝ} {n : ℕ} {game : Game l c}
    (hr : P.Room k m n)
    {σ : ℂ} (hne : σ ≠ 0)
    (good : Hot game n fee (P.platformGate k m b s t k σ))
    (f : Family (Wire m Sh (P.band k P.len)) (Mem T F k P.len)
      (Wire m Sh (P.band k 0)) (Mem T F k 0))
    (terminal : Cold game n (4 * fee) prec f)
    (physical : ∀ a y x,
      jacket G _ * cut y x (P.platformGate k m b s t (P.fence k) 1 a) =
        cut y x (f a) * jacket G _) :
    Facing (jacket G _) (jacket G _) game n fee prec ((1+H)*m)
      (P.raw k m b s t) := by
  have size (i) (hi : i ≤ P.len) :
      Real.log (card (P.bulk Sh k m i)) ≤ (1+H)*m := by
    simpa using wire_log m (Z := P.row k (P.flat k) i) (n := 1) hH hS
      (by simpa using hr.size i hi)
  refine ⟨size _ le_rfl, size _ (Nat.zero_le _), P.hot k m b s t hne good,
    _,_,_,_, wire_log m hH hS (hr.wide _ le_rfl),
    wire_log m hH hS (hr.wide _ (Nat.zero_le _)), f, terminal, fun a => ?_⟩
  have hm : (m:ℝ) ≤ (1+H)*m := le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨A,hA,hsmall⟩ := hr.out
  exact Drops.of_warp (wire_small (hsmall.mono hm)) (wire_small (hr.inp.mono hm))
    (Flow.extract
      (P.flow_platform k m b s t a (P.high k) (fun _ => P.high_fits) (P.fence k) 1)
      (P.flow_high k m b s t a) hA (P.switch_split _ _ _ _ P.le_high))
    (physical a) (jacket_wire ..) (jacket_wire ..)

end Plan

end OAI.NumberTheory.Transcendence.MumfordTate.B
