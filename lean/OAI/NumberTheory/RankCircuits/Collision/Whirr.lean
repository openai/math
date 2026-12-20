module

public import OAI.NumberTheory.RankCircuits.Collision.Sway
public import OAI.NumberTheory.RankCircuits.Torque.Game.Vote
public import OAI.NumberTheory.RankCircuits.Assembly.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Assembly Window

@[trop_unfold] def Pitch (a : ℝˢ) (x : ℝ) := HasSt a (Real.exp x)

lemma Pitch.root {a x} (p : Pitch a x) : HasSt (hsqrt a) (Real.exp (x/2)) := by
  have b : hsqrt a ≼ 1 := by trop
  have n : 0 < a := by trop [(HasSt.lt .zero p).mp (Real.exp_pos x)]
  have sq : (hsqrt a)^2 = a := by standardize with n; exact Real.sq_sqrt n.le
  have h := has_sts b
  have st := h.pow 2
  rw [sq] at st
  have nn := (HasSt.le .zero h).mpr (.of_le (by trop))
  rwa [Real.exp_half,← st.unique p, Real.sqrt_sq nn]

variable (d : Recipe) (q : Strip)

def pitchFactor (q : Strip) (x : ℝ) := Real.exp ((q.x-x)/2)

def stroke (g : ℝ) := q.δ d * g

lemma normRate {a x g v} (p : Pitch a x) (h : HasSt v g)
    {ε : ℝˢ} (e : 0 < ε) :
    HasSt (ε / std (d.N:ℝ) * v / (ε*hsqrt a))
      (stroke d q g * pitchFactor q x) := by
  rw [stroke, pitchFactor, mul_right_comm, q.exp_transfer,
    neg_div,Real.exp_neg]
  rw [mul_div_assoc,div_mul_eq_div_div]
  have n : 0 < (d.N:ℝ) := by cash [d.casts]
  convert ((p.root.inv (Real.exp_ne_zero _)).div (.of_std _) n.ne').mul h using 1
  field_simp

variable (i : lane)

def whirr := stroke d q (-2 * (q.σ * sign d i))
def wow := stroke d q (-2*d.η*jit i)

def note (x : ℝ) := q.paint d (sign d i) (jit i) x

lemma note_eq (x v : ℝ) :
    note d q i x v =
      (1-1/2)* (whirr d q i * clip q.C (pitchFactor q x * v)) +
      1/2 * (wow d q i * clip (q.C/d.η) (pitchFactor q x * v)) := by
  unfold note Strip.paint whirr wow stroke pitchFactor
  ring

lemma whirrWidth : HasSt (std (halfWidth d q)) (|whirr d q i| * q.C) := by
  have h : |q.σ * sign d i| = 1 := by cash [q.sign, sign_val d i]
  rw [whirr,stroke,abs_mul,abs_of_pos (q.δ_pos d),abs_mul,h]
  convert HasSt.of_std (halfWidth d q) using 1
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_one,mul_assoc]
  rfl

lemma wowWidth : HasSt (lip d q i) (|wow d q i| * (q.C/d.η)) := by
  rw [lip_eq,wow,stroke, abs_mul,abs_of_pos (q.δ_pos d),abs_mul,abs_mul,
      abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos d.jitter]
  convert (HasSt.of_std (halfWidth d q)).mul (jit_st i).abs using 1
  rw [show halfWidth d q = q.δ d * (2*q.C) by rfl]
  field_simp [d.jitter.ne']

def Bandpass (d : Recipe) (q : Strip) := d.rank = true → q.σ = 1

variable {a : ℝˢ} {x : ℝ} {ε : ℝˢ}

lemma whirr_rate (p : Pitch a x) (e : 0 < ε) (c : Bandpass d q) :
    HasSt (ask d q ε i / (ε*hsqrt a)) (whirr d q i * pitchFactor q x) := by
  rw [ask_eq, signed d q c]
  exact normRate d q p ((HasSt.ofNat 2).neg.mul (.of_std _)) e

lemma wow_rate (p : Pitch a x) (e : 0 < ε) :
    HasSt (murmur d ε i / (ε*hsqrt a)) (wow d q i * pitchFactor q x) := by
  rw [murmur_eq]
  exact normRate d q p (((HasSt.ofNat 2).neg.mul (.of_std _)).mul (jit_st i)) e

end OAI.NumberTheory.RankCircuits.Collision
