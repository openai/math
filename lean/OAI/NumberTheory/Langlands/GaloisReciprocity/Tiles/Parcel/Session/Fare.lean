module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Knobs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Map
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Kink

/-!
# Ticketing the sensor programs. Auditing for the poor-side sorts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Receiver]
open Scene Receiver

omit [Receiver] in
lemma cap_ok : Often (cap ≤ exp F) := by pace [glim_cap,rt]

private lemma fare_tick [Tick] (h : D.Good K F n) (hc : cap ≤ exp F) {b : Band}
    (hb : FitsBand F b) (s : Side) (a : Tone D) (m : Node) :
    Ticket K (4*(1+K)) (a.note s b m) := by
  have reed (r : Reed) : Ticket K (1+K) (a.note s b (.reed r)) := by
    rw [Tone.note_reed]
    apply Coupon.run
    refine ticket ?_ hb.toGood hc
    cases r
    · exact (h.echo _).budget _ _ hb
    · exact (h.bands _ hb).1
    · exact (h.bands _ hb).2
  have code : Ticket K (1+K) (a.note s b .code) :=
    ticket (h.budget s hb a.t a.key) hb.toGood hc
  have x := (reed .echo).add code
  have y := x.add (reed .cool)
  have z := y.add (reed .warm)
  match m with
  | .code => exact code.mono (by linarith)
  | .reed r => exact (reed r).mono (by linarith)
  | .after .echo => exact x.mono (by linarith)
  | .after .cool => exact y.mono (by linarith)
  | .after .warm => exact z.mono (by linarith)

variable {b c : ∀ [Tick], Band}

lemma ticket_note (hb : FieldOK b) (s : ∀ [Tick], Side) (a : ∀ [Tick], Tone D) (m : ∀ [Tick], Node) :
    Often (Ticket K (4*(1+K)) (a.note s b m)) :=
  ((sensor.and cap_ok).and hb.fits).imp fun ⟨⟨h,c⟩,g⟩ => fare_tick h c g s a m

lemma fund_note (hb : FieldOK b) (s : ∀ [Tick], Side) (a : ∀ [Tick], Tone D) (m : ∀ [Tick], Node) :
    Funded K (a.note s b m) :=
  ⟨_,by pace [],ticket_note hb s a m⟩

/-- Specialisation checked in the indicated direction. -/
def Calm (u : ∀ [Tick], Lane) (a : ∀ [Tick], Tone D) : Prop :=
  ∀ r : Reed, Often (Check u (a.note u.s u.b r.before) (a.note u.s u.b (.reed r)))

variable {s t : ∀ [Tick], Side} {p : ∀ [Tick], Nat.Primes}

lemma calm_vast (v : Vast L.toMill (line s t b c p)) (hb : FieldOK b)
    (a : ∀ [Tick], Tone D) : Calm (line s t b c p) a :=
  fun r => check_vast v (fund_note hb s a r.before) (fund_note hb s a (.reed r))

variable [Site]
open Finset

/-- Bad list for one ordered pair, one tone. -/
def list [Tick] (s t : Side) (b c : Band) (a : Tone D) :=
  univ.biUnion fun r : Reed =>
    blacklist atlas t c (a.note s b r.before) (a.note s b (.reed r))

lemma calm_good (r : Route p) {a : ∀ [Tick], Tone D} (h : Often (p ∉ list s t b c a)) :
    Calm (line s t b c p) a := fun j =>
  (h.and r).imp fun ⟨g,h⟩ => clean h fun m => g (mem_biUnion.mpr ⟨j,mem_univ _,m⟩)

lemma null_list (hb : FieldOK b) (hc : FieldOK c)
    (leg : Often (∀ p ∈ atlas, (line s t b c p).Legal L.toMill))
    (cheap : Negligible fuel (glim (b.other s / c.m))) (a : ∀ [Tick], Tone D) :
    Pan.Null (list s t b c a) := by
  let : Nonempty Reed := ⟨.echo⟩
  unfold list
  refine Pan.null_biUnion (by pace []) fun r =>
    null_blacklist world.works (hb.bench _) (hc.bench _) leg cheap
      (fund_note hb s a r.before) (fund_note hb s a (.reed r))

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
