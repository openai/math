module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.Stamps
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Horoscope
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Escort
import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.Sheet
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Concert.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Dawn.Distant
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Load.Letters

/-!
# Joint credentials at the measurement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

open Inspector KH _root_.Filter Billet Filigree Moray Wall

namespace ScheduleInput

variable [Serre.Available.{0}]
  (D : Daylight S) (r : Reservoir) (c : Census)
  {R : Type} {L : Lineup W R} (z : ScheduleInput L) (i : R)
  (f : Face) {m : L.Seal} {ι : Type} (a : ι → Item m)
  (g : ι → StampFamily L)
  (o : ι → Ribbon (L.donor i).out S)
  (w : Warranty (z.site i)) (d : Deck Rush.frame) (n : Records (z.site i)) (H : ℝ)
  (plan : Rush.Index → L.seat.script.Plan)

-- At an appointment, for an issued family of stamps, at one row:
-- we're authorized for this measurement, and can use `Almanac.read`.
structure Credentials : Prop where
  brace : ∃ bare, (position (z.site i) w f d n H).Brace D r (z.site i).K z.j bare
    (fun k => ((a k).salon i).pantry) (fun k => (a k).v) o
  distant k :
    let P := ((a k).salon i).pantry
    Distant d (z.site i).P.t f z.j (P.district D (a k).v) (P.rate D (z.site i).K)
      (o k) (L.turn i) (g k).stamps.banner ((g k).coffer i).mint
  spelling x : (Inspector.stage (position (z.site i) w f d n H) z.j).Spelling
    (L.turn i) plan x

variable {z i D r c f a g o w d n H plan}

lemma Credentials.flight [Fintype ι] (cred : z.Credentials D r i f a g o w d n H plan)
    {x} {y : ℚ} :
    let T := Inspector.stage (position (z.site i) w f d n H) z.j
    let districts := fun k => ((a k).salon i).pantry.district D (a k).v
    let rates := fun k => ((a k).salon i).pantry.rate D (z.site i).K
    T.Almanac (c.emblem (L.donor i).l) districts rates o x y →
    T.Flight districts (Finset.univ.sup o) x y (L.turn i) plan
      (fun k => (g k).stamps.banner) (fun k => ((g k).coffer i).mint) :=
  fun al => al.read cred.distant (cred.spelling x)

/-- Through Festival, thus also on sufficiently high widths
(via `Sage.concert` and `Concert.festival` on this Brace). -/
lemma Credentials.flight_of_festival [Fintype ι]
    (cred : z.Credentials D r i f a g o w d n H plan)
    (sage : Sage W D r c) {x} {y : ℚ} (hy : 0 < y) :
    let T := Inspector.stage (position (z.site i) w f d n H) z.j
    let districts := fun k => ((a k).salon i).pantry.district D (a k).v
    let rates := fun k => ((a k).salon i).pantry.rate D (z.site i).K
    T.Festival (c.emblem (L.donor i).l) districts rates o y x →
    T.Flight districts (Finset.univ.sup o) x y (L.turn i) plan
      (fun k => (g k).stamps.banner) (fun k => ((g k).coffer i).mint) := by
  obtain ⟨_,b⟩ := cred.brace
  exact fun fest => cred.flight ((sage.concert b).almanac hy fest)

open AG AG.Space

variable (z i)
  [ChowBM (z.site i).roster.k] [Biv (Space (z.site i).roster.k)]
  [Good (pt (z.site i).roster.k)] [AG.Orientation (z.site i).roster.k]
  [MarkActionLaws (z.site i).roster.p (z.site i).roster.k (z.site i).roster.n (z.site i).roster.E]
  [ChainOrientation (z.site i).roster.p (z.site i).roster.k (z.site i).roster.n (z.site i).roster.E]
  [TileOrientation (z.site i).roster.p (z.site i).roster.k (z.site i).roster.n (z.site i).roster.E]
  [WTProgram (z.site i).roster] [ChartChow (z.site i).roster.k]

abbrev Worksheet (D : Daylight S) (r : Reservoir)
    (f : Face) (a : ι → Item m) (o : ι → Ribbon (L.donor i).out S) :=
  TraceCharge.Sheet D r (z.site i) f (z.site i).K (t := fun k => (a k).e.request i)
    (fun k => (a k).p i) (fun k => (a k).cache i) (fun k => (a k).v) o

variable (sg : Sage W D r c) (cov : z.cove i f)
  (issued : ∀ k, z.Issued D r c f (a k) (g k))

include sg cov issued

/-- Get a sheet from issuance, given the redemption guarantee from
`Siting.stockOption` for the chosen tokens. -/
lemma worksheet
    (redeem : ∀ k Y, (((a k).e.request i).salon ((a k).p i) Y).Stock r →
      TraceCharge.Stock r (z.site i) ((a k).e.request i) ((a k).p i) Y)
    (disj : Pairwise fun k k' =>
      Disjoint ((a k).v.coin (L.donor i).l) ((a k').v.coin (L.donor i).l)) :
    ∃ o, z.Worksheet i D r f a o :=
  sheet_of_stock (z.site i) (Q := L.center m i) (fun k => (a k).e.request i)
    (p := fun k => (a k).p i) (Y := fun k => (a k).cache i)
    (fun k => (a k).v) disj (sg.frond (L.donor i)).fuel cov
    (fun k => redeem k _ ((issued k).stock i))

variable (w)

/-- Now combine the two choices (stamp issuance with worksheet;
appointment). -/
theorem credentials
    (arm : Locker.Armoire (z.site i).g r)
    (sheet : z.Worksheet i D r f a o)
    (prepared : Prepared (z.site i) d n)
    (shares : z.pack.Shares f d plan i n)
    (ann : z.t.Annotates d) (cover : d.Covers f)
    (hw : Eligible (z.site i) H) :
    z.Credentials D r i f a g o w d n H plan := by
  obtain ⟨bare,b⟩ := sheet.brace arm cov (prepared.arena w cov.ne cover hw)
  refine ⟨⟨bare,b⟩, ?_, ?_⟩
  · intro k
    exact ((issued k).dawn i cov ann).distant
      (sg.frond (L.donor i)) (play b).toBerth (sheet.clear k)
  · intro x A marker test
    filter_upwards [shares, test.load.readable prepared.under.valid] with j eq rd
    exact (eq _ rd.1 rd.2).symm

end ScheduleInput
end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip
