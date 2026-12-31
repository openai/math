module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Organ
public import OAI.NumberTheory.Langlands.LatticeModifications.MeshSwitch
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Wobble a knob to make a switch

Secants with branch clearance on the two sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Mesh Rates Real

def wobble (m : Micro) (u : ℝ) := u / m.M^4

namespace Ticket

variable {x : Chip} {m : Micro} {u : ℝ} {J : Pin}
variable {A : Type*} [Zero A] [MetricSpace A]

section
variable (J : Pin) (z δ : ℝ)

def low : Knob := ⟨J.cap,2*δ,z⟩
def high : Knob := ⟨J.cap,0,z+2*δ⟩
def flat : Knob := ⟨J.cap,δ,z+δ⟩

lemma blend_mid : blend (low J z δ) (high J z δ) (1/2) = flat J z δ := by
  unfold low high flat blend
  dsimp only
  congr 1 <;> ring

lemma bill_high (hδ : 0 ≤ δ) {d} (h : z+2*δ ≤ d) (base) :
    J.bill base d (high J z δ) = J.bill base d (flat J z δ) + J.width * δ := by
  unfold high flat bill
  dsimp only
  rw [min_eq_right (by linarith),min_eq_right (by linarith)]
  ring

lemma bill_low (hδ : 0 ≤ δ) {d} (h : d ≤ z-2*δ) (base) :
    J.bill base d (low J z δ) = J.bill base d (flat J z δ) + J.width * δ := by
  unfold low flat bill
  dsimp only
  rw [min_eq_left (by linarith),min_eq_left (by linarith)]
  ring

end

local notation "δ" => wobble m u

variable (T : Ticket m u J A) (z : ℝ)

/-- Chord switching at `z`. -/
def chord : Chord A :=
  let minus := T.probe (low J z δ)
  let plus := T.probe (high J z δ)
  ⟨interp minus plus (1/2), plus, minus, 0⟩

structure Plays (o : Organ x m) (J : Pin) (u z : ℝ) : Prop where
  hu : 0 < u
  low : J.Fits (low J z (wobble m u))
  high : J.Fits (high J z (wobble m u))
  loud : m.M⁻¹ ≤ J.power
  tune : (o.a+notch m)^2 * (2*J.power) ≤ (o.amp * J.width)^2

namespace Plays

variable [CAT0 A]
variable {z} {o : Organ x m} (h : Plays o J u z)

include h

lemma short : dist (T.chord z).b 0 ≤ m.lg^7 * J.cap := by
  have a := T.short h.low
  have b := T.short h.high
  rw [dist_comm] at a b
  refine (dist_interp_le _ _ _ (by norm_num) (by norm_num)).trans ?_
  grw [a,b]
  unfold Ticket.low Ticket.high
  dsimp only
  linarith

lemma dist_sq :
    |(T.chord z).d^2 - 2*J.power*δ^2| ≤ (u/m.M^100)^2 := by
  have q := T.sq h.low h.high
  have e : J.sq T.base (Ticket.low J z δ) (Ticket.high J z δ) = 8*J.power*δ^2 := by
    unfold Ticket.low Ticket.high Pin.sq
    dsimp only
    ring
  rw [e,abs_le] at q
  unfold Chord.d chord
  dsimp only
  rw [dist_comm,dist_interp_right _ _ (by norm_num) (by norm_num),abs_le]
  constructor <;> linarith [sq_nonneg (u/m.M^100)]

lemma good : (T.chord z).Good := by
  refine ⟨rfl,lt_of_le_of_ne dist_nonneg (Ne.symm ?_)⟩
  intro e
  have le := (abs_le.mp (h.dist_sq T)).1
  change (T.chord z).d = 0 at e
  rw [e] at le
  have : (u/m.M^100)^2 < 2*J.power*δ^2 := by
    growth unfold [wobble] [o.hm,h.hu,h.loud]
  linarith

lemma d_le : (T.chord z).d ≤ √(2*J.power)*δ + u/m.M^100 := by
  have le := (abs_le.mp (h.dist_sq T)).2
  have hu := h.hu
  have hp := T.op.power_pos
  have d : 0 ≤ δ := by unfold wobble; positivity
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [add_sq,mul_pow,sq_sqrt (by positivity)]
  unfold Chord.d at le
  linarith [show 0 ≤ 2 * (√(2*J.power)*δ) * (u/m.M^100) by positivity]

lemma reach :
    (T.chord z).d * o.a ≤
      o.amp * (J.width * δ - (dull m u + u/m.M^100)) := by
  have hu := h.hu
  have hp := T.op.power_pos
  have d : 0 ≤ δ := by unfold wobble; positivity
  have ha := o.ha.pos
  have hn := notch_pos m
  have tune : (o.a + notch m) * √(2*J.power) ≤ o.amp * J.width := by
    apply (sq_le_sq₀ (by positivity) (mul_pos o.amp_pos T.op.width_pos).le).mp
    rw [mul_pow, sq_sqrt (by positivity)]
    exact h.tune
  have err : u/m.M^100 * o.a + o.amp * (dull m u + u/m.M^100) ≤
      notch m * √(2*J.power) * δ := by
    growth unfold [wobble,dull,notch] [o.hm,hu,o.ha,o.amp_le,h.loud]
  grw [h.d_le T]
  linear_combination δ * tune + err

variable {T} {ξ : Tits A} {d : ℝ}

lemma price {exact} (k : T.Heard ξ d exact) :
    Price exact (dull m u) (J.bill T.base d (flat J z δ))
      (beta ξ 0 (T.chord z).b) := by
  rw [← blend_mid]
  exact k.interp_price o.hm h.hu h.low h.high ⟨by norm_num, by norm_num⟩

private lemma compare (k : T.Heard ξ d True)
    {w} (hw : J.Fits w) (he : J.bill T.base d w = J.bill T.base d (flat J z δ) + J.width*δ) :
    (T.chord z).d * o.a ≤ o.amp * beta ξ (T.chord z).b (T.probe w) :=
  (h.reach T).trans (mul_le_mul_of_nonneg_left (by
    linarith [(h.price k).hi trivial,(k.price hw).lo,beta_add ξ 0 (T.chord z).b (T.probe w)])
    o.amp_pos.le)

lemma pos (k : T.Heard ξ d True) (hd : z+2*δ ≤ d) :
    (T.chord z).Pos o.a o.amp ξ := by
  have d0 : 0 ≤ δ := by unfold wobble; have := h.hu; positivity
  rw [Chord.Pos,show (T.chord z).offset = 0 from rfl,add_zero]
  exact h.compare k h.high (bill_high _ _ _ d0 hd _)

lemma neg (k : T.Heard ξ d True) (hd : d ≤ z-2*δ) :
    (T.chord z).Neg o.a o.amp ξ := by
  have d0 : 0 ≤ δ := by unfold wobble; have := h.hu; positivity
  rw [Chord.Neg,show (T.chord z).offset = 0 from rfl,sub_zero]
  exact h.compare k h.low (bill_low _ _ _ d0 hd _)

end Plays
end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
