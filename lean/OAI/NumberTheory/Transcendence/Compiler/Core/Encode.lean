module

public import OAI.NumberTheory.Transcendence.Compiler.Core.Numeric
public import OAI.NumberTheory.Transcendence.Compiler.Samples
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-!
# Polynomials for the reading operation

Use two nested cube grids, both in the unit polydisk, of width k
and 3k. The latter provides padding so that evaluating at `z - w`
always lands exactly on-grid at target queries w and z.

`pin` is the small-grid Lagrange indicator (used both on the base
point and on the exchanging state variable).
`ask` is a joint large-grid Lagrange indicator (on both memory
variables).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

/-! ## Coefficients in spanning exponents -/

theorem norm_extend {A B V : Type} [SeminormedAddCommGroup V]
    {h : ℝ} (f : A → B) (g : A → V)
    (hg : ∀ a, ‖g a‖ ≤ exp h) (b : B) :
    ‖Function.extend f g (fun _ => 0) b‖ ≤ exp h := by
  rw [Function.extend]
  split
  · exact hg _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

namespace Spans
open PolyAction

variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)

def letter (h : Spans d a) (m : Mon σ d) : U := (h m.val m.le).choose

theorem letter_val (m : Mon σ d) : a (h.letter m) = m.val := (h m.val m.le).choose_spec

theorem inj : Function.Injective h.letter := by
  intro m n e
  apply Mon.ext
  rw [← letter_val h, ← letter_val h, e]

def encode (h : Spans d a) (p : MvPolynomial σ ℂ) : U → ℂ :=
  Function.extend h.letter (fun m => coeff m.val p) (fun _ => 0)

theorem norm_encode {p : MvPolynomial σ ℂ} {t : ℝ} (hp : ∀ m, ‖coeff m p‖ ≤ exp t)
    (u : U) : ‖h.encode p u‖ ≤ exp t :=
  norm_extend _ _ (fun _ => hp _) u

theorem decode [Finite σ] [Fintype U] {p : MvPolynomial σ ℂ} (hp : p.totalDegree ≤ d)
    (x : σ → ℂ) :
    ∑ u, powMon (a u) x * h.encode p u = eval x p := by
  rw [← coeffVec_dotProduct x hp]
  symm
  unfold dotProduct
  refine Fintype.sum_of_injective h.letter h.inj _ _ ?_ ?_
  · intro u hu
    rw [encode, Function.extend_apply' _ _ _ hu, mul_zero]
  · intro m
    rw [h.letter_val, encode, h.inj.extend_apply, mul_comm]
    rfl

end Spans

theorem norm_powMon_le_one {σ : Type} (m : σ →₀ ℕ) {x : σ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖powMon m x‖ ≤ 1 := by
  rw [powMon, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx _)

/-! ## Nested grids -/

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

def shortFin (i : Fin s.k) : Fin (3*s.k) := ⟨i, by have := i.isLt; omega⟩

def tiny (i : Fin s.k) := unitPoint (3*s.k) (s.shortFin i)

theorem tiny_tame : Tame ((3*s.k : ℕ) : ℝ) s.tiny where
  nonneg := by positivity
  norm_le i := (unitPoint_tame _).norm_le _
  sep i j h := (unitPoint_tame _).sep _ _ (fun e => by
    have t := congrArg Fin.val e
    exact h (Fin.ext t))

def node (x : σ → Fin s.k) : σ → ℂ := fun i => s.tiny (x i)

theorem node_norm (x : σ → Fin s.k) (i : σ) : ‖s.node x i‖ ≤ 1 := unitPoint_norm _

def zShift (z : s.ZGrid) (i : s.B) : Fin (3*s.k) :=
  ⟨(z i).val + s.k, by have := (z i).isLt; omega⟩

def zNode (z : s.ZGrid) : s.B → ℂ := fun i => unitPoint _ (s.zShift z i)

theorem zNode_norm (z : s.ZGrid) (i) : ‖s.zNode z i‖ ≤ 1 := unitPoint_norm _

def joint (x : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(x i).val + s.k, by have := (x i).isLt; omega⟩)
    (fun i => s.shortFin (y i))

def diff (z : s.ZGrid) (w : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(s.zShift z i).val - (w i).val,
    (Nat.sub_le ..).trans_lt (s.zShift z i).isLt⟩)
    (fun i => s.shortFin (y i))

theorem joint_diff (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    s.diff z w t = s.joint x y ↔ z = s.plus x w ∧ t = y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inl i))
      simp only [diff, joint, zShift, Sum.elim_inl] at hi
      apply Fin.ext
      change (z i).val = (x i).val + (w i).val
      have := (w i).isLt
      omega
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inr i))
      exact Fin.ext hi
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i with
    | inr => rfl
    | inl i =>
      apply Fin.ext
      simp only [diff, joint, Sum.elim_inl, zShift, plus]
      omega

theorem query_diff (z : s.ZGrid) (w : s.XGrid) (t : s.YGrid) :
    Sum.elim (s.zNode z - s.node w) (s.node t) =
      fun i => unitPoint _ (s.diff z w t i) := by
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    have le : (w i).val ≤ (s.zShift z i).val :=
      (w i).isLt.le.trans (Nat.le_add_left ..)
    simp only [Sum.elim_inl, Pi.sub_apply, zNode, unitPoint, node, tiny, shortFin, diff,
      Nat.cast_sub le, sub_div]

variable [Fintype σ]

def pin (x : σ → Fin s.k) : MvPolynomial σ ℂ := mvL (fun _ => s.tiny) x

def ask (x : s.XGrid) (y : s.YGrid) : MvPolynomial (s.B ⊕ s.H) ℂ :=
  mvL (fun _ => unitPoint _) (s.joint x y)

theorem pin_eval (x w : σ → Fin s.k) :
    eval (s.node w) (s.pin x) = if w = x then 1 else 0 :=
  eval_mvL_grid x (fun _ => s.tiny_tame.injective) w

theorem ask_eval (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y) =
      if z = s.plus x w ∧ t = y then 1 else 0 := by
  rw [s.query_diff]
  exact (eval_mvL_grid (s.joint x y) (fun _ => (unitPoint_tame _).injective) (s.diff z w t)).trans
    (if_congr (s.joint_diff ..) rfl rfl)

theorem pin_deg (x : σ → Fin s.k) :
    (s.pin x).totalDegree ≤ card σ * s.k := by
  refine (totalDegree_mvL _ x).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem ask_deg (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ (s.b+s.h) * (3*s.k) := by
  refine (totalDegree_mvL _ (s.joint x y)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem pin_ok (y : s.YGrid) : (s.pin y).totalDegree ≤ s.degree :=
  (s.pin_deg y).trans
    (Nat.mul_le_mul_right _ (show s.h ≤ 4 * (s.b+s.h) by omega))

theorem combined_deg :
    s.b * s.k + (s.b+s.h) * (3*s.k) ≤ s.degree := by
  calc
    _ ≤ (s.b+s.h) * s.k + (s.b+s.h) * (3*s.k) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) le_rfl
    _ = _ := by unfold degree; ring

theorem ask_ok (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ s.degree :=
  (s.ask_deg x y).trans ((Nat.le_add_left ..).trans s.combined_deg)

theorem response (w x : s.XGrid) (y : s.YGrid) (z : s.ZGrid) (t : s.YGrid) :
    ∃ p : MvPolynomial s.B ℂ, p.totalDegree ≤ s.degree ∧
      ∀ u, eval u p = eval u (s.pin w) *
        eval (Sum.elim (s.zNode z - u) (s.node t)) (s.ask x y) := by
  let f : s.B ⊕ s.H → MvPolynomial s.B ℂ :=
    Sum.elim (fun i => C (s.zNode z i) - X i) (fun i => C (s.node t i))
  refine ⟨s.pin w * bind₁ f (s.ask x y), ?_, fun u => ?_⟩
  · have hf (i) : (f i).totalDegree ≤ 1 := by
      cases i with
      | inl => exact (totalDegree_sub _ _).trans (by simp)
      | inr => simp [f]
    have hg := totalDegree_bind₁_le hf (s.ask x y)
    rw [mul_one] at hg
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (s.pin_deg w) (hg.trans (s.ask_deg x y))).trans s.combined_deg)
  · have e : Sum.elim (s.zNode z - u) (s.node t) = fun i => eval u (f i) := by
      funext i
      cases i <;> simp [f]
    rw [map_mul, e]
    exact congrArg (_ * ·) (eval₂Hom_bind₁ (.id ℂ) u f _)

namespace Valid

variable {s} (v : s.Valid) {q : ℝ}
include v

theorem pin_cost (hq : 0 ≤ q) (y : s.YGrid) (m) :
    ‖coeff m (s.pin y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => s.tiny_tame) y m).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq v.slack_h (by omega))

theorem ask_cost (hq : 0 ≤ q) (x : s.XGrid) (y : s.YGrid) (m) :
    ‖coeff m (s.ask x y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => unitPoint_tame _) (s.joint x y) m).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq (by rw [Nat.cast_add]; exact v.slack_sum) le_rfl)

theorem base_cost (hq : 0 ≤ q) (w : s.XGrid)
    {u : s.B → ℂ} (hu : ∀ i, ‖u i‖ ≤ exp (q / s.k)) :
    ‖eval u (s.pin w)‖ ≤ exp (s.fee q) := by
  refine (norm_eval_mvL (fun _ => s.tiny_tame)
    (div_nonneg hq v.k_pos.le) hu w).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.sample_cost hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
