module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.SmokeBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SourceSpring

/-!
# Year-local assay for the current

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

/-- Picker and attempted root, for testing free prices. -/
structure Pool (v : Arena S B) where
  u : v.Pick
  Y : v.Years → Tokens

namespace Pool
variable (z : v.Pool)

def paste (r : v.turret.T → v.Pool) : v.Pool where
  u t := (r t).u t
  Y y := (r y.1).Y y

def test (m : v.Years → Marker) (b : v.FareTag) (t : v.turret.T) :=
  RoleSpare v.wheel.U (z.Y ∘ Prod.mk t) ∧
  ∀ᶠ i in v.wheel.U.f,
    let y := (t,i)
    z.Y y ⊆ (v.st.K y).tokens ∧ (z.Y y).Fits v.F ∧
    (z.Y y).width = b.year y ∧ (z.Y y).Plain ∧
    (v.st.K y).Marked (z.Y y) (m y) ∧ (m y).For v.F ∧ v.st.Gate (m y)

theorem reads {m b} : (∀ᶠ t in v.U.f, z.test m b t) ↔ v.Post b m z.Y := by
  constructor
  · intro h
    exact ⟨⟨year h fun _ e => e.2.mono fun _ g => g.1,
      year h fun _ e => e.2.mono fun _ g => g.2.1⟩,
      h.mono fun _ e => e.1,
      year h fun _ e => e.2.mono fun _ g => g.2.2.1,
      year h fun _ e => e.2.mono fun _ g => g.2.2.2⟩
  · intro h
    have g := (UFrame.eventually_prod v.U).mp
      (h.allowed.valid.and (h.allowed.fits.and (h.width.and h.ink)))
    exact (g.and h.trim).mono fun _ e => ⟨e.2,e.1⟩

def free (P : v.Envelope L) (b : v.FareTag) (t : v.turret.T) :=
  ∀ᶠ i in v.wheel.U.f, (P.lamp z.u (t,i)).Free ((P.office z.u).duo.hi b.yaw (t,i) (z.Y (t,i)))

end Pool

namespace Envelope
lemma Spring.outer {m b δ} (h : P.Spring m b δ) :
    ∀ᶠ t in v.U.f, ∀ z : v.Pool, z.test m b t → z.free P b t := by
  cases isEmpty_or_nonempty v.Pool
  · exact .of_forall fun _ z => isEmptyElim z
  rw [UFrame.eventually_forall]
  intro z
  by_cases e : ∀ᶠ t in v.U.f, (z t).test m b t
  · let r := Pool.paste z
    have f := h.free r.u (r.reads.mp e)
    exact ((UFrame.eventually_prod v.U).mp f).mono fun _ g _ => g
  · rw [← Ultrafilter.eventually_not] at e
    exact e.mono fun _ g x => (g x).elim
end Envelope

/-- Also a bid and context, for testing payment (`SingleCheck`). -/
structure Stream (v : Arena S B) extends Pool v where
  g : TokensBid Y
  A : v.Years → Tokens
  m : v.Years → Marker

namespace Stream
variable (z : v.Stream)

def paste (w : v.turret.T → v.Stream) : v.Stream where
  toPool := Pool.paste fun t => (w t).toPool
  g y := (w y.1).g y
  A y := (w y.1).A y
  m y := (w y.1).m y

/-- Year-local assay for post: note here we require explicit noise budget, not an
asymptotic condition. This is needed so tests stitch. -/
def run (P : v.Envelope L) (m : v.Years → Marker) (b : v.FareTag) (δ : v.Noise)
    (x : Qty) (t : v.turret.T) :=
  z.test m b t ∧ v.Syllable x t z.A z.m ∧
  ∀ᶠ i in v.wheel.U.f,
    let y := (t,i)
    Shallow (P.lamp z.u y) ((P.office z.u).duo.hi b.yaw y (z.Y y)) (δ y (z.u t)) (z.g y) ∧
    (z.A y).Plain ∧ Disjoint (z.A y) (z.Y y) ∧ (v.st.K y).Before (z.Y y) (z.m y).word

lemma mix {w : v.turret.T → v.Stream} {m b δ x t} (h : (w t).run P m b δ x t) :
    (paste w).run P m b δ x t :=
  ⟨h.1,⟨h.2.1.role,h.2.1.age⟩,h.2.2⟩

theorem read {m b δ x} (white : v.F.White x) (h : ∀ᶠ t in v.U.f, z.run P m b δ x t) :
    v.Post b m z.Y ∧ P.GoodBid b δ z.u z.g ∧
      OrdMark v.wide x z.A z.m ∧ Fits v.wide z.A z.m z.Y :=
  ⟨z.reads.mp (h.mono fun _ e => e.1),
   year h fun _ e => e.2.2.mono fun _ g => g.1,
   ⟨mark_syllables white (h.mono fun _ e => e.2.1),
     year h fun _ e => e.2.2.mono fun _ g => g.2.1⟩,
   year h fun _ e => e.2.2.mono fun _ g => g.2.2.1,
   year h fun _ e => e.2.2.mono fun _ g => g.2.2.2⟩

theorem write {m b δ x} (p : v.Post b m z.Y) (g : P.GoodBid b δ z.u z.g)
    (o : OrdMark v.st x z.A z.m) (f : Fits v.st z.A z.m z.Y) :
    ∀ᶠ t in v.U.f, z.run P m b δ x t :=
  (z.reads.mpr p).and ((syllables o.toMark).and ((UFrame.eventually_prod v.U).mp
    (Filter.Eventually.and g (o.plain.and (f.disj.and f.before)))))

end Stream

namespace Envelope

variable (P) (m : v.Years → Marker) (b : ℕ → v.FareTag) (δ : ℕ → v.Noise)

def failTest (c : Bool) (x : Qty) (f : v.m.Q.Yaw) : Turret.Assay v.turret I v.Stream where
  test t k _ z := z.run P m (b k) (δ k) x t
  cost t k j z i := P.failCost z.u z.g z.A z.m c ((Sway.const _ j).drift,f)
    (v.horizon (b k).yaw) (t,i)
  mix z := ⟨Stream.paste z, fun _ _ _ h => ⟨Stream.mix h,rfl⟩⟩

def slackTest (x : Qty) (f : v.m.Q.Yaw) : Turret.Assay v.turret I v.Stream where
  test t k _ z := z.run P m (b k) (δ k) x t
  cost t k j z i := P.slackCost z.u z.g z.A z.m ((Sway.const _ j).drift,f)
    (v.horizon (b k).yaw) (t,i)
  mix z := ⟨Stream.paste z, fun _ _ _ h => ⟨Stream.mix h,rfl⟩⟩

variable {P m b δ}

lemma cheapFail {k} (h : P.Spring m (b k) (δ k)) (c x a)
    (w : v.F.White x) (e : v.clear x a) :
    (P.failTest m b δ c x a.2).Cheap v.wheel.U (fun _ => k) a.1 := by
  intro z hz
  obtain ⟨p,g,o,f⟩ := z.read (P:=P) (m:=m) (b:=b k) (δ:=δ k) w hz
  exact (h.check _ _ p g x a z.A z.m e o f).1 c

lemma cheapSlack (good : v.m.Good) {k} (h : P.Spring m (b k) (δ k)) (x a)
    (w : v.F.White x) (e : v.bright x a) :
    (P.slackTest m b δ x a.2).Cheap v.wheel.U (fun _ => k) a.1 := by
  intro z hz
  obtain ⟨p,g,o,f⟩ := z.read (P:=P) (m:=m) (b:=b k) (δ:=δ k) w hz
  exact (h.check _ _ p g x a z.A z.m (e.clear good) o f).2 e

end Envelope
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
