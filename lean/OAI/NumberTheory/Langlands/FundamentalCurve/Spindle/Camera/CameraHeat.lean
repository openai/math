module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraGood
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CameraSend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AdCost
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollColumn
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.EchoTensor

/-!
# Heat and residual error along moving phases
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

namespace Camera
variable (a : Camera U Λ H)

variable {w : Tree}

lemma pure_spool (d : Drift M I w) (x y i) :
    Pure (a.spool w i).s (a.send d x i) (a.send d y i) := by
  induction w with
  | leaf =>
    rw [a.leaf,a.leaf]
    exact pure_wave (a.row i).s _ _ _ _ _
  | pair u v ih jh =>
    exact Pure.tensor (s := (a.spool u i).s) (t := (a.spool v i).s) _ _
      (ih (d.sub Sum.inl) (x ∘ Tree.fst) (y ∘ Tree.fst))
      (jh (d.sub Sum.inr) (x ∘ Tree.snd) (y ∘ Tree.snd))

variable {d : Drift M I w} {p : Phase M w} (hd : d.Follows U p)
include hd

lemma echo_spool (x y) : Tendsto (fun i => (a.spooler w i).echo
    (a.send d x i) (a.send d y i)) U.f (𝓝 0) := by
  induction w with
  | leaf =>
    simp only [a.leaf]
    change Tendsto (fun i => (a.row i).echo _ _) _ _
    simp only [Sleeve.echo_wave]
    simpa only [mul_zero] using! ((hd.lim_scale ()).pow 4).mul (a.fair.e (fun j => x ((),j)) (fun j => y ((),j)))
  | pair u v ih jh =>
    have k := (ih (hd.sub Sum.inl) (x ∘ Tree.fst) (y ∘ Tree.fst)).add
      (jh (hd.sub Sum.inr) (x ∘ Tree.snd) (y ∘ Tree.snd))
    rw [add_zero] at k
    exact k.congr (fun i => ((a.spoolScroll u i).echo_pair (a.spoolScroll v i)
      (a.spoolScroll (u.pair v) i) (a.valid u i) (a.valid v i)
      (a.send d x i) (a.send d y i)).symm)

lemma due_spool (x y) : Tendsto (fun i => (a.spooler w i).due
    (a.send d x i) (a.send d y i)) U.f (𝓝 0) :=
  (a.echo_spool hd x y).congr fun i => by
    rw [Sleeve.due_eq (a.valid w i).sheet (a.valid w i).pos (a.pure_spool d x y i),
      a.spool_size,one_mul]

lemma heat_spool (x) : Tendsto (fun i => (heater H).heat
    (a.spooler w i) (a.send d x i)) U.f (𝓝 0) := by
  induction w with
  | leaf =>
    simp only [a.leaf]
    let y := fun j => x ((),j)
    have t := ((hd.lim_scale ()).pow 4).mul (((a.fair.v y).const_mul (M.a^2)).sub
      ((a.fair.e y y).const_mul (2*M.a)))
    simp only [mul_zero,sub_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun i => div_nonneg ENNReal.toReal_nonneg ((len C).nonneg _))
      (fun i => (a.fair.valid i).upper a.stove.pin a.stove.cmp (a.band i)
        (d.phase i ()) (d.scale i ()) y)
  | pair u v ih jh =>
    have k := (ih (hd.sub Sum.inl) (x ∘ Tree.fst)).add
      (jh (hd.sub Sum.inr) (x ∘ Tree.snd))
    rw [add_zero] at k
    exact k.congr fun i => ((a.spoolScroll u i).heat_pair (a.spoolScroll v i)
      (a.spoolScroll (u.pair v) i) (a.valid u i) (a.valid v i)
      a.stove (a.send d x i)).symm

lemma cool_spool (x) : Tendsto (fun i =>
    ((a.spooler w i).tension (M.square (a.send d x i))).toReal) U.f (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (a.heat_spool hd x)
    (fun i => ENNReal.toReal_nonneg) ?_
  intro i
  have k := (a.valid w i).lower a.stove.pin (a.send d x i)
  rwa [Sleeve.cool,a.spool_size,div_one] at k

lemma due (c x y) : Tendsto (fun i => (a.roll w c i).due
    (a.send d x i) (a.send d y i)) U.f (𝓝 0) := by
  have t := (a.due_spool hd x y).const_mul (Fintype.card c.pos : ℝ)
  rw [mul_zero] at t
  exact t.congr fun i => ((a.spoolScroll w i).due_col (a.spool_good w i)
    (a.valid w i).sheet (a.dial w c i) (a.send d x i) (a.send d y i)).symm

lemma tension (c x) : Tendsto (fun i =>
    ((a.roll w c i).tension (M.square (a.send d x i))).toReal) U.f (𝓝 0) := by
  have t := (a.cool_spool hd x).mul_const (Fintype.card c.pos : ℝ)
  rw [zero_mul] at t
  refine t.congr fun i => ?_
  rw [(a.spoolScroll w i).tension_col (a.spool_good w i)
    (a.valid w i).sheet (a.dial w c i) (M.psd_square (a.send d x i)), ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

lemma heat (c x) : Tendsto (fun i =>
    ((a.roll w c i).heat H (a.send d x i)).toReal) U.f (𝓝 0) := by
  have t := ((a.tension hd c x).const_mul (M.a^2)).sub
    ((a.due hd c x x).const_mul (2*M.a))
  rw [mul_zero,mul_zero,sub_self] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => ENNReal.toReal_nonneg) (fun i =>
      (a.thick w c i).due_le a.stove.pin a.stove.cmp _)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
