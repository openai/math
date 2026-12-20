/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Trio
public import OAI.NumberTheory.RankCircuits.SQ.Relay.Family

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Trio

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} (q : k.Trio)


def pile : Deck := ⟨Unit ⊕ Bool⟩

def high : pile := Sum.inl ()
def low (i : Bool) : pile := Sum.inr i

def fan {P : pile → Sort*} (h : P high) (l : ∀ i, P (low i)) : ∀ i, P i
  | .inl _ => h
  | .inr i => l i

def game : Sweep k pile where
  s := fan q.H q.L
  group := fan high (fun _ => low false)
  side := fan false id
  pair := by
    rintro (_|i) (_|j)
    · exact fun _ _ => rfl
    · intro h; cases h
    · intro h; cases h
    · exact fun _ e => congrArg low e
  apart := by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact (apart_cross (q.cross j)).2
    · exact (apart_cross (q.cross i)).1
    · exact (h rfl).elim
  good := fan q.goodH q.goodL
  A := 24*q.A
  stop := q.A
  η := k.pitch q.A
  wall := fun _ => q.A
  radius := fan (20*q.A) (fun _ => 4*q.A)
  fine := k.pitch_spec q.cap
  span_ok := by xtrop only [q.cap]
  stop_ok := q.cap
  wall_ok _ := q.cap
  radius_ok := by rintro (_|_); all_goals simp only [fan]; xtrop only [q.cap]
  room := by cash only [q.one]
  cover := by rintro (_|_); all_goals simp only [fan]; cash only [q.one]
  aligned := (k.pitchRail q.cap).mark.trans (by simpa using mark_mul (ε := q.A) 24)
  stop_mark := (k.pitchRail q.cap).mark
  wall_mark _ := (k.pitchRail q.cap).mark
  radius_mark := by
    rintro (_|_)
    · exact (k.pitchRail q.cap).mark.trans (by simpa [fan] using mark_mul (ε := q.A) 20)
    · exact (k.pitchRail q.cap).mark.trans (by simpa [fan] using mark_mul (ε := q.A) 4)
  kappa := q.κ
  alpha := fan q.αH q.αL
  tilt_ok := q.tilt
  speed_ok := fan q.coefH q.coefL
  limit := by
    rintro (_|i) <;> simp only [fan]
    · cash only [q.activeH]
    · cash only [q.activeL i]
  bias := fun _ => 0
  bias_mark _ := mark_zero
  bias_bound := by rintro (_|_); all_goals simp only [fan]; cash only [q.one]
  trigger _ := Or.inr (by simp)
  force := by simp

def ridge : q.game.Ridge Unit Bool where
  cover := Equiv.refl _
  link _ i := ⟨fun h => (by cases h), q.cross i⟩
  co _ _ := rfl

theorem whole (i) : q.game.Whole i := by
  cases i <;> simp only [Sweep.Whole,game,fan] <;> cash only [q.one]

theorem tall (i) : q.game.Tall (low i) high :=
  ⟨q.whole _, show q.A + 4*q.A + q.A ≤ 20*q.A by cash only [q.one]⟩

theorem activation_high : q.game.activation high = q.pH := by
  change 2*q.αH*(20*q.A) = _
  rw [pH]; ring

theorem activation_low (i) : q.game.activation (low i) = q.pL i := by
  change 2*q.αL i*(4*q.A) = _
  rw [pL]; ring

theorem two_sum (f : Bool → ℝˢ) : ∑ i, f i = both f := by rw [Fintype.sum_bool,add_comm,both]

theorem pile_sum (f : pile → ℝˢ) :
    ∑ i, f i = f high + both (fun i => f (low i)) := by
  change (∑ i : Unit ⊕ Bool, f i) = _
  rw [Fintype.sum_sum_type,Fintype.sum_unique,two_sum]
  rfl

def plume := ∑ i, q.game.activation i * (q.game.s i).nu

theorem plume_ok : 0 ≤ q.plume ∧ k.f.Mod q.plume := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => by xtrop only [q.game.active_ok i])
  · exact mod_finset_sum _ (fun i _ => by xtrop only [q.game.active_ok i,q.game.good i])

theorem cap_bound : q.game.cap ≤ q.C ∧ k.f.Mod q.C := by
  have e : q.C = 100*q.A*q.κ + 2*q.plume := by
    simp only [plume,pile_sum,activation_high,activation_low]; rfl
  have n : q.game.cap =ₐ[z.G.v] 2*q.κ*(24*q.A) + 3/2*q.plume := q.game.cap_eq
  rw [e]
  xtrop +cash only [q.plume_ok,q.cap,q.tilt,n]

/-- Public grid to target sheet grid. -/
theorem target_on {κC : HX.Sig z.G} {C : HX z.G κC} {V : C.Obj} {Y : V.Flag}
    (i) (h : Y.On q.grid) : Y.On (q.game.face i).grid :=
  (k.pitchRail q.cap).rebox _ h ((k.pitchRail q.cap).box h)

/-- Selected outputs on public grid. -/
theorem public_on {κC : HX.Sig z.G} {C : HX z.G κC} {V : C.Obj} {Y : V.Flag}
    (h : Y.On q.game.tape.grid) (b : Y.box q.A) : Y.On q.grid :=
  q.game.tape.rebox (k.pitchRail q.cap) h b

end OAI.NumberTheory.RankCircuits.SQ.Setup.Trio
