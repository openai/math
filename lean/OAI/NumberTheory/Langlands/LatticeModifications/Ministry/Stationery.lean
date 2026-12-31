module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Funded
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy

/-!
# Choice of month accounts

Rather than fix one repricing at each pick, work with any usable sale
with leakage control on that pick. This allows extra requirements,
e.g. depending on mask weights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

namespace Frame
variable (f : Frame Ω R) (k : R.Pick)

abbrev spotDate (t : R.T) : ℕ × Worth.Mask S := (f.n t, f.spot k t)

def filter : UFrame (ℕ × Worth.Mask S) :=
  ⟨R.U.ultra.map (f.spotDate k)⟩

lemma map_filter : R.U.f.map (f.spotDate k) = (f.filter k).f := rfl

variable {f}

lemma Good.age (ok : f.Good) : Tendsto Prod.fst (f.filter k).f atTop :=
  tendsto_map'_iff.mpr ok.late

lemma Good.pos (ok : f.Good) :
    ∀ᶠ a in (f.filter k).f, 0 < Worth.mass Ω a.2 :=
  eventually_map.mpr (.of_forall fun t => (ok.mass t (k t)) ▸ f.pos t (k t))

end Frame

namespace Floor

variable (Q : Floor r h e) (paint : Worth.Paint S r)

abbrev Economy (offers : e.O.Sale → Prop) (allows : Province l → Prop) : Prop :=
  Worth.Economy r Q.D e paint Q.Z offers allows

/-- A usable sale controlling leakage on this pick. -/
structure Permits (f : Frame Ω R) (k : R.Pick) (u : e.O.Sale) : Prop where
  usable : e.Usable u
  dribble : Worth.Dribble r Q.D e paint Q.Z (f.filter k) u


structure Operational : Prop where
  basic : Q.Basic
  slack : Slack r
  sound (d : Bool) : (Q.unary d).Sound
  stable : Q.Stable
  paved : Q.Paved
  season {R : Turret} {f : Frame Ω R} {k : R.Pick} {u} : f.Good → Q.Permits paint f k u →
    (f.leaf e paint k).Profit Q u ∧ Q.Inherits (f.leaf e paint k) u

variable {Q paint}
variable {offers : e.O.Sale → Prop} {allows : Province l → Prop}

lemma permit (q : Q.Economy paint offers allows) {f : Frame Ω R} (ok : f.Good) (k : R.Pick) :
    ∃ u, offers u ∧ Q.Permits paint f k u := by
  obtain ⟨u,ou,x,y⟩ := (q.picker _ (ok.age k) (ok.pos k)).2
  exact ⟨u,ou,x,y⟩

lemma Operational.funded (q : Q.Operational paint) (ec : Q.Economy paint offers allows) :
    Q.Funded paint offers where
  basic := q.basic
  slack := q.slack
  sound := q.sound
  stable := q.stable
  paved := q.paved
  year _ k ok := by
    obtain ⟨u,ou,r⟩ := permit ec ok k
    exact ⟨u,ou,q.season ok r⟩

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
