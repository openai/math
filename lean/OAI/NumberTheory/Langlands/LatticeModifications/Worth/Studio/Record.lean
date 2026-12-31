module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Act

/-! # Record the era -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

variable {i : I} (day : P.Day D i)

abbrev seat : day.ride.Seat s.slots s.Pair :=
  fun e _ => st.screen.stays.both e

open Classical in
def pic : day.ride.box.Still s.Pair := fun A f =>
  if e : A.slots = s.slots then
    if v : day.ride.box.valid A then day.ride.poster (st.seat day e) v f else ⊥
  else ⊥

lemma recording : day.ride.Recording day.train (st.seat day) (reg D z i) (st.pic day) where
  rise := day.rise st.bases
  plugged := day.plugged
  payer _ _ := congrArg Register.mk (funext (st.screen.prints.acct _ _))
  photo _ ha _ v := dite_eq_left ha.slots |>.trans (dite_eq_left v)

lemma photo {A} (x : Passenger P r D z i A) (fee) :
    st.pic day A fee = x.roof fee :=
  (st.recording day).photo A x.listed fee x.valid

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
