/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Dialer
public import OAI.NumberTheory.RankCircuits.Assembly.Dance

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param St Tally Ballet

omit [PlaceAPI]

/-- Diagonal low-energy. -/
def Still (p : Param) : Prop := p.θ = 0 ∧ p.v ≤ p.h

lemma still_y : Still (y 0) := ⟨rfl,le_rfl⟩
lemma still_east {r} (hr : 0 < r) (G : Gear r) : Still (G.east 0) :=
  ⟨rfl, div_nonneg hr.le ((by norm_num : (0:ℝ) ≤ 1).trans G.hm)⟩

lemma still_shear (r : ℝ) {p p'} (h : Still p) (h' : Still p') (k) :
    dsq r (p.shear k) p' - dsq r p p' ≤ 2 * k^2 := by
  rw [dsq_theta _ p p' (h.1.trans h'.1.symm),dsq]
  simp only [Param.row,shear,h.1,h'.1,zero_add]
  have e := Real.exp_le_one_iff.mpr
    (show (p.v-p.h+p'.v-p'.h)/2 ≤ 0 by linarith [h.2,h'.2])
  linear_combination (SPD.dsq_hv_le p.h p.v p'.h p'.v k 0) + (2*k^2)*e

namespace Strip
variable (q : Strip) (d : Recipe) (ε : ℝˢ)

local notation "T" => tempo d ε
local notation "δ'" => std (q.δ d)

/-- Arc factor. -/
@[internal] def vaneFactor (a) := std (Real.sqrt q.s) / hsqrt (q.arc wing a).a

lemma vane_bound (a) : 0 ≤ q.vaneFactor a ∧ q.vaneFactor a ≤ 1 := by
  have t := q.base_le wing a
  unfold vaneFactor
  generalize (q.arc wing a).a = b at *
  standardize with t
  exact ⟨by positivity, div_le_one_of_le₀ (Real.sqrt_le_sqrt t) (by positivity)⟩

lemma tempo_bias (u a) :
    q.bias wing (T*u) a = ε * (q.vaneFactor a * (δ'*u)) := by
  unfold bias vaneFactor tempo
  generalize hsqrt (q.arc wing a).a = b
  standardize
  unfold δ
  have p := q.s_pos
  field_simp

def thrust := hexpect wing.law (fun a => 2 * q.vaneFactor a ^ 2)

lemma thrust_bounds : 0 ≤ q.thrust ∧ q.thrust ≤ 2 := by
  unfold thrust
  constructor
  · focus_sum
    intros; positivity
  · focus_sum
    intro a; cash [q.vane_bound a]

variable {ε}

lemma curve_vane (r) {p p'} (h : Still p) (h' : Still p') (u) :
    q.curve wing r (T*u) p p' - std (dsq r p p') ≤ q.thrust * (ε * (δ'*u))^2 := by
  unfold curve thrust
  focus_sum
  intro a
  rw [slant,tempo_bias]
  generalize δ'*u = b
  generalize q.vaneFactor a = f
  standardize
  exact (still_shear r h h' _).trans_eq (by ring)

lemma curve_gentle (r) (u) :
    q.thrust * (ε * (δ'*u))^2 - 4 * |ε * (δ'*u)|^3 ≤
      q.curve wing r (T*u) (y 0) (y 0) := by
  unfold curve thrust
  focus_sum
  intro a
  rw [slant,tempo_bias]
  have h := q.vane_bound a
  generalize δ'*u = b
  generalize q.vaneFactor a = f at *
  standardize with h
  rw [dsq_comm]
  apply le_trans _ (shear_origin _ _).1
  rw [mul_left_comm ε f,abs_mul f, mul_pow f]
  have l : (|f| * |ε*b|)^3 ≤ |ε*b|^3 := by
    gcongr; exact mul_le_of_le_one_left (abs_nonneg _) (by cash)
  push_cast
  linarith

lemma curve_paced (r) (pos : 0 < ε) {p p'} (h : Still p) (h' : Still p') (u) :
    (q.curve wing r (T*u) p p' - std (dsq r p p')) / ε^2 ≤ 2 * (δ'*u)^2 := by
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  refine (q.curve_vane d r h h' u).trans ?_
  linear_combination (ε*(δ'*u))^2*q.thrust_bounds.2

lemma curve_gentle_eq (r) (h : Pace ε) {u} (m : u ≼ 1) :
    q.curve wing r (T*u) (y 0) (y 0) / ε^2 =ₐ[2] q.thrust * (δ'*u)^2 := by
  have hi := q.curve_vane d (ε:=ε) r still_y still_y u
  rw [dsq_self,show std (0:ℝ) = 0 by standardize; rfl,sub_zero] at hi
  have e : q.curve wing r (T*u) (y 0) (y 0) -
      q.thrust * (ε * (δ'*u))^2 ≺ ε^2 := by
    trop only [hi,q.curve_gentle d (ε:=ε) r u,m,h]
  rw [AlmostEq,div_sub' (by trop only [h]),mul_left_comm (ε^2),← mul_pow]
  trop only [e]
