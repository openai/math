module

public import OAI.NumberTheory.Langlands.LatticeModifications.Civic.Province
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Activation
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Reference
import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Live.Pitch
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Lanyard
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Constant
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Heater and Theater assembly

Common ordinary credentials via Reactor.
W credentials via Basin and Billet, using the sector replication.
This file also combines with the K issuance to prove the Charter.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Civic

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve Supply Solo Billet Basin
open Reactor Legation Twilight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {T : Tower W.B} [T.ProductLaws]

/-- On a short palette the ordinary criteria kick in, even without
a Poster. -/
theorem heat {I : Type} [Nonempty I] (z : Table W T I) (s : Style S)
    (r : ∀ d, s.Ready (z.entry d).l)
    {f : Face} {X} (ne : f.Nonempty)
    (h : ∀ d, s.Short (z.entry d).o.p f X)
    (on : Live z.watch) : Perigone.Heater z s r f X where
  fixed d := on.fixed_of_sample _ _ s f X (r d) (h d)
  knot t := (z.walk s r).knot_of_globe s.J r f X ne h
    (on.globe _ t z.entry s f X r h)
  hydra t := on.hydra _ t z.entry s f X r h

variable {u : Theater W} [Absorption T.K] {a : Dusk.Watch W T}
  {M R : T.Lock} {D : Daylight S} {x : Poster u}

private lemma warm (on : Live a) (ok : x.Valid D) (v : Audience u a M) :
    v.Heater x :=
  have := u.nonempty
  heat v.table u.s (u.entry_ready T) ok.nonempty (fun _ => ok.short) on

private lemma tuneIn (v : Audience u a M)
    {g : Audience u a R} {z : Voice x g}
    {d : u.I} {I : Type} {U : UFrame I} {k : Deck U} {f n}
    (vi : (z.q d).p.Viable) (r : (z.q d).p.RankDeck f k n)
    (p : Signal U M g n) : Sample (x.row a M d) x.face := by
  rw [x.row_eq v]
  refine (r.heard vi (v.turn d) ?_).sample
  exact p.mono fun _ ⟨w, sub, unary, h⟩ =>
    ⟨w, sub, unary, reached_push (a.sheet (u.entry T d).donor).still h⟩

open Inspector Moray Wall Filigree

variable [Reamp.{0}] [Serre.Available.{0}]
  {r : Reservoir} {c : Census}

private theorem fill
    (fare : Gild.Fare u.g)
    (faculty : Faculty W D r c)
    (frond : ∀ d : u.I, Frond D r c (u.donor d).out u.l)
    {x : Poster u} {g : Audience u a R}
    {σ : Shop u} {k : σ.request.Package} {v : S.FanMap}
    (hx : x.Valid D) (hs : σ.Framed) (hk : σ.Funded r k)
    (front : v.front ⊆ σ.market)
    (pool : Circuit g D) :
    Shelf x D r c g σ k v := by
  obtain ⟨d⟩ := u.nonempty
  obtain ⟨stock, parcel⟩ := Exhibit.constant (e := σ.exhibit g) (r := r) (b := fun _ => k)
    (fun _ => fare) (σ.good g hs) (fun _ => hk)
  obtain ⟨N, _, G, cut, points⟩ := parcel v
  obtain ⟨u'⟩ := seasoning_exists (u.s.a.nodup false)
  -- Can use even a single row's gems, at all donors: the marker job
  -- itself and its typed coordinates are constant over the sector.
  let A : Coffer u.g N := ⟨G d, u'.thrum _ rfl⟩
  have typed : (σ.exhibit g).Typed v (fun _ => A) := by
    intro n
    obtain ⟨i, ne, y, h⟩ := points n
    exact ⟨i, ne, y, fun _ => h d⟩
  refine ⟨frond, stock d, hx, N, A, typed, ?_⟩
  intro α _ _ rte
  -- At any finite roster.
  have out := pool.roster rte
  have e := out.earn _ _ hx.nonempty fun _ => hx.short
  have good := (σ.good g hs).reindex rte
  have bright := e.bright _ good {
    inlay := let ⟨i, t⟩ := hs.inlay; ⟨i, fun _ => t⟩
    mask _ := hs.mask
    white w := let ⟨z, m, t⟩ := hs.white w; ⟨z, m, fun _ => t⟩
  }
  obtain ⟨s, p⟩ := Exhibit.ship (e := (σ.exhibit g).reindex rte)
    (b := fun _ => k) (Y := fun _ => σ.Y)
    out.ready faculty good (fun _ => stock d) e.trip bright front
    (fun _ => G d) u' (fun _ => cut d) (by
      intro n
      obtain ⟨i, ne, y, h⟩ := points n
      exact ⟨i, ne, y, fun _ => h d⟩)
  refine ⟨s, fun i _ _ sub cove _ => ?_⟩
  -- The Polish credential is expressed using the voice's Stay on the
  -- outside, but its fields don't care about e.g. the choice of agenda.
  rcases p i sub cove with ⟨⟨ctable, ok, made, punch, endowed, wax⟩, east⟩
  exact ⟨⟨ctable, ok, made, punch, endowed, wax⟩, east⟩

open ArithmeticShtukas GlobalLanglandsGroup in
/-- We can execute the charter at any Theater on a good day,
at any stellar watch. -/
theorem assemble [W.Excellent] [Diplomatic W] [Atrise.RectorAPI]
    [T.Valid] [LevelPolicy T.K] [HasPicard T.K] (ha : a.Stellar)
    (on : Live a) (b : Basin.Basin W D)
    (fare : Gild.Fare u.g)
    (faculty : Faculty W D r c)
    (frond : ∀ d : u.I, Frond D r c (u.donor d).out u.l) :
    Charter u a D r c :=
  let ⟨d₀⟩ := u.nonempty
  have seat M : Nonempty (Audience u a M) :=
    (b.dress a (u.entry T d₀) M).elim fun v => ⟨⟨v⟩⟩
  { audience := seat
    stock {σ k} hs hk :=
      let ⟨g⟩ := seat (Dusk.gal W T)
      (Exhibit.constant (e := σ.exhibit g) (b := fun _ => k) (fun _ => fare)
        (σ.good g hs) (fun _ => hk)).1 d₀
    council g ok h := (g.circuit b ha h).council ok
    shelf {_ _} g {_ _ _} ok h hs hk front :=
      fill fare faculty frond ok hs hk front (g.circuit b ha h)
    ticket {_ _ v _ _ _ _ _} ok h := (v.circuit b ha h).ticket ok r
    fixed {_ M d} ok :=
      let ⟨v⟩ := seat M
      (warm on ok v).fixed d
    licensed v d ok := (warm on ok v).licensed d ok
    united v ok := (warm on ok v).united ok
    signal {_ M} :=
      let ⟨v⟩ := seat M
      tuneIn v
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Civic
