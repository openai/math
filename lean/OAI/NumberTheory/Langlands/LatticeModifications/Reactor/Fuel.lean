module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Strays
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Vesper
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.LatticeModifications.Driver
import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Detection
import OAI.NumberTheory.Langlands.LatticeModifications.Compatible
import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Shadow.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lattice

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false

open Legation Dusk Twilight Supply Tender ArithmeticIntersections.Arith FundamentalCurve GlobalLanglandsGroup _root_.Filter Perigone

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {M R E : WireSys B.N} {D : Type}

/-- Descend a globe from R to M, using the detection law in a common extension E. -/
theorem descent (x : D → Legation.Row S E) (f : Face) (c : D)
    (sched : ∀ i, (x i).t.sched = (x c).t.sched)
    (G : Galaxy M E) (e : R.Emb E) (backs : (x c).Backs f)
    (det : ∀ g, ∃ P, Detects G (x c) f g P ∧ P)
    (start : Globe (fun i => behind (x i) e) f) :
    Globe (fun i => behind (x i) G.inc) f := by
  obtain ⟨q, h⟩ := start
  suffices Shadow f q e.spec G.inc x c by exact this.globe Place.strong
  refine ⟨sched, fun U => (h U).1.supple, ?_, ?_⟩
  · intro I U A z r y p i
    exact (h U).2 i _ _ r y p
  intro I U A z r
  obtain ⟨y, p⟩ := (h U).1.rich A z r
  refine ⟨y, fun i => G.hull (e (y i)), p, ?_, .of_forall fun _ => G.contained _⟩
  have wins : (x c).Wins U A z (fun i => e (y i)) := (h U).2 c _ _ r y p
  exact hull_wins backs det r wins
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {T : Tower W.B} [T.ProductLaws]

public structure Fuel (a : Watch W T) : Prop where
  income (d : Entry W T) : d.o.Income d.l
  strays (d : Entry W T) : Wand.Strays S d.o
  range : Range a Visitor.Valid
  daisle : Daisle S W.bg W.good

namespace Fuel

variable {a : Watch W T} (h : Fuel a)
  {d : Entry W T} {s : Style S} {f : Face} {x : Col → S.clock.Color}

omit [VelocityKit] in
lemma plain_eq : (Visitor.plain d).row a s x = row a (gal W T) d s x :=
  congrArg (fun p => (⟨p.o, p.l, _, p.turn, s.near p.l x⟩ :
    Legation.Row S (B := W.bg) (gal W T).unary)) (Visitor.pier_plain d a)

include h

lemma backs [Vesper] (M : T.Lock) (ready : s.Ready d.l) (short : s.Short d.o.p f x) :
    (row a M d s x).Backs f :=
  ⟨h.income d, (Vesper.sky ready short.clear).near⟩

/-- A common criterion for the ordinary tests at the Gal level,
for all eligible visitors at once. -/
lemma gal_supply
    (ready : s.Ready d.l) (short : s.Short d.o.p f x) :
    ∃ q : Quote S (B := W.bg) (gal W T).unary, ∀ {I : Type} (U : UFrame I),
      Ripe (fun _ => q) U f ∧
      ∀ v : Visitor W T, v.Valid → s.Ready v.l → s.Short v.d.o.p f x →
        Refines (fun _ => q) (fun _ => (v.row a s x).toll) U f := by
  let D := {v : Visitor W T // v.Valid ∧ s.Ready v.l ∧ s.Short v.d.o.p f x}
  have : Nonempty D := ⟨.mk (.plain d) ⟨Visitor.valid_plain d, ready, short⟩⟩
  obtain ⟨_, ok⟩ := h.range (fun i : D => i.val) (fun i => i.property.1)
  have morning := ok.morning id (fun i => i.property.2.1) (fun i => i.property.2.2)
  obtain ⟨q, hq⟩ := h.daisle.globe morning (fun i => W.good_o _ _ i.val.d.strong _)
  exact ⟨q, fun U => ⟨(hq U).1, fun v hv r sh => (hq U).2 ⟨v, hv, r, sh⟩⟩⟩

-- First consider a split donor winning twice, for two scopes.

lemma twin [Vesper] (M : T.Lock) (l : S.Scope d.o.p)
    (sp : d.l.theta = 1) (sp' : l.theta = 1)
    (ready : s.Ready d.l) (ready' : s.Ready l) (short : s.Short d.o.p f x)
    (k : T.K) (rot : ∀ x, l.τ (GalCompact.artin T.K S.split k x) = d.l.τ x)
    {I : Type} {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}
    (r : Rate U f A z) {u u' : Bid S (B := W.bg) (fun _ : I => M.unary) (lot A z)}
    (wins : (row a M d s x).Wins U A z u)
    (wins' : ∀ n, ∀ᶠ i in U.f, Terrain.tender d.o (s.near l x) (lot A z i) n
      ((row a M d s x).turn (u' i))) :
    let P := ∀ (e : S.Emb) x, GalCompact.artin T.K S.split k (e x) = e x
    ((∃ᶠ i in U.f, rdist (u i) (u' i) ≤ 0.2 * rk (u i)) → P) ∧ (P → Near U u u') := by
  have backs := h.backs M ready short
  constructor
  · intro freq e y
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (r.single ▸ Nat.zero_lt_one : 0 < A.slots.card)
    let g := (row a M d s x).turn
    have close : ∃ᶠ i in U.f, rdist (g (u i)) (g (u' i)) ≤ 0.2 * rk (g (u i)) := by
      simpa only [rdist_map, g.rk_app]
    obtain ⟨i, _, hi⟩ := ready.covers e
    have he := Wand.Strays.latch (t := s.near d.l x) (m := fun i => g (u i))
      (m' := fun i => g (u' i)) (h.strays d) backs.fits.legal
      (Vesper.sky ready' short.clear).near.legal sp sp' rfl rfl r hj ready.ordinary
      (by exact wins) (by exact wins') close i
    rw [hi] at he
    apply l.τ.injective
    exact (rot _).trans (DFunLike.congr_fun he y)
  · intro p
    have agree (e : S.Emb) (y) : d.l.τ (e y) = l.τ (e y) := by rw [← rot, p]
    refine backs.near r wins fun n => (wins' n).mono fun i hi => ?_
    rwa [← s.compatible x sp sp' agree] at hi

variable [Vesper] [Absorption T.K] [PNT.Chebotarev]

lemma detects (M : T.Lock) (ready : s.Ready d.l) (short : s.Short d.o.p f x)
    (g : Fin (orbit M).n) (k : T.K)
    (eqn : ((orbit M).twirl g).comp (peek M (gal W T)) =
      (peek M (gal W T)).comp ((gal W T).shift (1, k))) :
    Detects (B := W.bg) (orbit M) (row a (large M) d s x) f g
      (∀ (e : S.Emb) x, GalCompact.artin T.K S.split k (e x) = e x) := by
  intro I U A z r
  -- invite a split donor and a rotated visitor
  obtain ⟨c, large_prime, sp, splits⟩ := driver W T d.o.p.val
  obtain ⟨l, sp', place, cast, rot⟩ := splits (GalCompact.artin T.K S.split k)
  let v : Visitor W T := ⟨c, k, l⟩
  have valid : v.Valid := ⟨place, cast, rot⟩
  have sto := short.up large_prime.le
  have rc := ready.split c.l sp
  have rv := ready.split l sp'
  -- take one winner for everyone at Gal level
  obtain ⟨q, hq⟩ := h.gal_supply ready short
  obtain ⟨m, hm⟩ := (hq U).1.rich A z r
  have hv := (hq U).2 v valid rv sto A z r m hm
  have plain (d : Entry W T) (rd : s.Ready d.l) (sd : s.Short d.o.p f x) :
      (row a (gal W T) d s x).Wins U A z m := by
    have := (hq U).2 (.plain d) (Visitor.valid_plain d) rd sd A z r m hm
    rwa [plain_eq] at this
  -- include this winner into the enlarged level.
  refine ⟨fun i => peek M (gal W T) (m i), plain d ready short, ?_⟩
  -- compare it with the twirl using the split donor
  refine h.twin (large M) (d := c) l sp sp' rc rv sto k rot r (plain c rc sto) ?_
  intro n
  refine (hv n).mono fun i hi => ?_
  rw [← WireSys.Emb.comp_app ((orbit M).twirl g), eqn]
  exact hi

lemma fixed (M : T.Lock) (ready : s.Ready d.l) (short : s.Short d.o.p f x)
    (probe : Probe (B := W.bg) (orbit M) (row a (large M) d s x) f) :
    Fixed M := by
  intro k hk
  obtain ⟨g, eqn⟩ := galaxy_peek_surj M _ (gal_open W T) k hk
  exact Detects.of_probe (h.detects M ready short g k eqn) (h.backs _ ready short) probe

lemma globe (M : T.Lock) (fixed : Fixed M) {D : Type} [Nonempty D] (d : D → Entry W T)
    (ready : ∀ i, s.Ready (d i).l) (short : ∀ i, s.Short (d i).o.p f x) :
    Globe (fun i => row a M (d i) s x) f := by
  obtain ⟨c⟩ := ‹Nonempty D›
  have start : Globe (fun i => row a (gal W T) (d i) s x) f := by
    obtain ⟨q, hq⟩ := h.gal_supply (ready c) (short c)
    refine ⟨q, fun U => ⟨(hq U).1, fun i => ?_⟩⟩
    have hi := (hq U).2 (.plain (d i)) (Visitor.valid_plain _) (ready i) (short i)
    rwa [plain_eq] at hi
  refine descent (fun i => row a (large M) (d i) s x) f c (fun _ => rfl)
    (orbit M) (peek M (gal W T)) (h.backs _ (ready c) (short c)) ?_ start
  intro g
  obtain ⟨k, hk, eqn⟩ := galaxy_peek M _ (gal_open W T) g
  exact ⟨_, h.detects M (ready c) (short c) g k eqn, fixed k hk⟩

public theorem live : Live a where
  fixed M _ _ _ _ := h.fixed M
  backs M _ _ _ _ := h.backs M
  globe M fix _ _ d _ _ _ := h.globe M fix d

end Fuel
end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
