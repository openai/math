module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Amity
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LaneOps

/-!
# The program matching for a route outside a null set
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver]
open Scene Site Receiver

variable (d : Level) (i j : ∀ [Tick], Row) {p : ∀ [Tick], Nat.Primes}

omit [Receiver] in
lemma Route.reach (r : Route p) : Often ((boat d i j p).InReach F) :=
  (((lo_ok i).fits.and (hi_ok d j).fits).and r.valid).imp fun ⟨⟨a,b⟩,c,e⟩ => ⟨a,b,c,e⟩

open Finset

/-- Single null set, independent of panel choices.
Check the treble only, from high to low, for all main-level row pairs. -/
def avoid [Tick] : Finset Nat.Primes :=
  univ.biUnion fun i => univ.biUnion fun j =>
    list .high .low (hi .main j) (lo i) (.treble D)

lemma avoid_null : Pan.Null avoid := by
  have mr : Moderate fuel (glim ↑(Fintype.card Row)) :=
    credit.subpower.moderate.trans moderate_row
  unfold avoid
  refine Pan.null_biUnion mr fun i => Pan.null_biUnion mr fun j =>
    null_list (hi_ok ..) (lo_ok _) ?_ (fast .main i j).right _
  exact (legal .main i j).imp fun g p h => (g p h).flip

def Clear (p : ∀ [Tick], Nat.Primes) := Often (p ∉ avoid)

private lemma calm (r : Route p) (c : Clear p) :
    Calm (boat .main i j p).lane.flip (.treble D) := by
  refine calm_good (s := .high) (t := .low) (b := hi .main j) (c := lo i) r ?_
  exact Often.imp c fun g e => g (mem_biUnion.mpr ⟨i,mem_univ _,
    mem_biUnion.mpr ⟨j,mem_univ _,e⟩⟩)

local instance [Tick] : Nonempty (Tone D) := ⟨.treble D⟩

/-- Main matches always choose a key with the sensor's shearing law. -/
lemma Clear.match (r : Route p) (c : Clear p) :
    ∃ (a : ∀ [Tick], Bool → Tone D) (f : ∀ [Tick], (boat .main i j p).Tile → Bool),
      Amity (boat .main i j p) a (fun _ => .treble D) f ∧
      Often (∀ l, (a l).Tuned K F (lo i)) := by
  have reach := r.reach .main i j
  obtain ⟨a,g⟩ := ((sensor.and reach).imp fun ⟨s,h⟩ =>
    (boat .main i j p).match_down s h).choose
  obtain ⟨f,g⟩ := g.choose
  refine ⟨a,f,⟨lo_ok _,hi_ok ..,reach,.inl (r.out ..),?_,fun _ => calm i j r c,
    g.imp fun h => h.1⟩,g.imp fun h => h.2⟩
  exact fun _ => calm_vast (s := .low) (t := .high) (p := p)
    (b := lo i) (c := hi .main j) (r.out ..) (lo_ok _) _

/-- For detachment: from low to high, with an optional second audit. -/
lemma auxiliary (a : ∀ [Tick], Tone D) {bad : ∀ [Tick], Finset Nat.Primes} (n : Pan.Null bad) :
    ∃ (p : ∀ [Tick], Nat.Primes)
      (t : ∀ [Tick], Bool → Tone D) (f : ∀ [Tick], (boat .aux i i p).Tile → Bool),
      Station p ∧ Often (p ∉ bad) ∧ Amity (boat .aux i i p) (fun _ => a) t f := by
  have l := null_list (lo_ok i) (hi_ok .aux i) (s := .low) (t := .high)
    (legal .aux i i) (fast .aux i i).left a
  obtain ⟨p,st,no⟩ := pick_station (l.union n)
  have r := st.route
  have reach := r.reach .aux i i
  obtain ⟨t,g⟩ := ((sensor.and reach).imp fun ⟨s,h⟩ =>
    (boat .aux i i p).match_up s h a).choose
  obtain ⟨f,g⟩ := g.choose
  refine ⟨p,t,f,st,no.imp fun h e => h (mem_union.mpr (.inr e)),
    lo_ok _,hi_ok ..,reach,.inr (r.back ..),fun _ => ?_,fun _ => ?_,g⟩
  · exact calm_good r (no.imp fun h e => h (mem_union.mpr (.inl e)))
  · exact calm_vast (s := .high) (t := .low) (p := p)
      (b := hi .aux i) (c := lo i) (r.back ..) (hi_ok ..) _

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
