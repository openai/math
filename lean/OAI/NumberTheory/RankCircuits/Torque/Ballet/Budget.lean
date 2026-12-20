/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Run

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


variable (d q m K)

/-- Literal radius within round. -/
def radius (x : ℝ) := q.δ d * (q.C + 5*x)

/-- Rate for gate duration. -/
def rate := K*q.premium d + 16*m*(100*room d q K)

/-- Price allowance for session within round. -/
def toll (x : ℝ) := 2*q.δ d * (q.C + x) * rate d q m K

/-- Price allowance for entire round (pair *sum*). -/
def bill :=
  2 * toll d q m K q.C + (m/2) * (41*room d q K * (K*q.δ d))

def factor := 8*K + 12800*m*K + (41/2)*m*K^2

lemma radius_mono : Monotone (radius d q) :=
  fun _ _ _ => by unfold radius; gcongr; exact (q.δ_pos d).le

lemma radius_final : radius d q q.C ≤ 8 * (1+q.C) * q.δ d := by
  unfold radius
  rw [mul_comm]; gcongr
  · exact (q.δ_pos d).le
  · linarith [q.clip]

variable {m K} (mp : 0 < m) (kp : 1 ≤ K)
include mp kp

lemma rate_pos : 0 < rate d q m K := by
  cash [q.premium_pos d,(room_bounds d q kp).1] unfold [rate]

lemma toll_mono : Monotone (toll d q m K) :=
  fun _ _ _ => by
    have := rate_pos d q mp kp
    have := q.δ_pos d
    unfold toll; gcongr

lemma factor_one : 1 ≤ factor m K := by cash unfold [factor]


theorem total_bill : d.N * bill d q m K ≤ factor m K * q.loss d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.sticky_budget d)
    (le_trans zero_le_one (factor_one mp kp)))
  rw [mul_assoc (d.N:ℝ), mul_left_comm (factor m K)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold bill toll rate room factor
  have := q.premium_pos d
  have := q.clip
  have := q.δ_pos d
  have : 0 < 1 + q.C + d.N * q.tail := by have := q.tail_pos; positivity
  generalize 1 + q.C + d.N * q.tail = L at *
  have : 0 < K := by linarith
  apply sub_nonneg.mp
  ring_nf
  positivity
