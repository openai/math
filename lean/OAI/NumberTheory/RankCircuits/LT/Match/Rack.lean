module
public import OAI.NumberTheory.RankCircuits.LT.Match.Tail

/-! Finite projectors and level. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

section
variable {R : Type*} [Monoid R] {x y z : R}

lemma absorb (h : x*y=y) (k : y*z=z) : x*z=z := by rw [← k, ← mul_assoc, h]

lemma absorb_mul (h : x*y=y) (z) : x*(y*z)=y*z := by rw [← mul_assoc,h]

lemma self_mul [StarMul R] (a : star x = x) (b : star y = y) (c : Commute x y) :
    star (x*y) = x*y := by rw [star_mul, a, b, c.eq]

end

namespace Side
variable (P : Side m K)

def R : Parcel K := P.W * P.tail

def Q : Parcel K := P.e.v.eI * P.R

lemma R_local : P.R.Local P.e.away :=
  (P.pad.rooted.mono (P.e.sub_away P.e.bad)).mul (P.tail_local.mono P.outer_away)

lemma Q_quiet : Quiet S P.Q :=
  (Quiet.iw _).mul ((Quiet.pad P.pad).mul P.tail_quiet)

lemma W_tail : Commute P.W P.tail :=
  P.pad.rooted.commute P.tail_local P.bad_outer

lemma I_R : Commute P.e.v.eI P.R :=
  P.e.v.eI_local.commute P.R_local P.e.disjoint_away

lemma Q_self : star P.Q = P.Q :=
  self_mul P.e.v.star_eI (self_mul P.pad.selfadj P.tail_self P.W_tail) P.I_R

lemma Q_W : P.W * P.Q = P.Q := by
  rw [Q,P.I_R.eq]
  exact absorb_mul (absorb_mul P.pad.idem _) _

lemma Q_tail : P.tail * P.Q = P.Q := by
  rw [Q,P.I_R.eq,R,P.W_tail.eq]
  exact absorb_mul (absorb_mul P.tail_idem _) _

lemma Q_I : P.e.v.eI * P.Q = P.Q := absorb_mul P.e.v.eI_mul_self _

lemma Q_ball {j} (hj : j ≠ P.e) : j.v.eK * P.Q = P.Q :=
  absorb (P.tail_ball hj) P.Q_tail

lemma Q_iw (j : Key K S) : j.v.eI * P.Q = P.Q := by
  by_cases e : j = P.e
  · subst j; exact P.Q_I
  exact absorb j.v.eI_mul_eK (P.Q_ball e)

lemma Q_level : Ade.leftLevel K P.Q := by
  apply Hush.level
  rw [← P.fin_parts]
  exact ((Hush.iw _).of_project P.Q_I).union
    (((Hush.bad P.pad).of_project P.Q_W).union
      ((Hush.patch P.outer_fin).of_project P.Q_tail) P.bad_outer)
    (P.e.disjoint_away.mono_right P.away_parts)

lemma Q_note {f} {l : Line K S} (a : Plays f l) (hw : P.W.act f = f) :
    Note f P.Q 1 := by
  have w := Note.played a.cont hw
  have i := (a.sphere P.e).project one_ne_zero P.e.v.eI_mul_eK
  simpa only [Q,R,one_mul] using i.mul (w.mul (P.tail_note a))

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
