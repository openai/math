module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Hangar
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof

/-!
# Over the apron

When both aprons are available, use the sale right into the
next lobby, then postcompose to get a ticket at any mint.
That gives us the second leg; we use the usual showcase for the
other leg and get the Bridge with its proper rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open _root_.CategoryTheory DG Lab PIT Wall Chord

variable {I D σ : Type} [AddCommGroup D] [Finite σ] {R : Roster} {S : Wall.Shape R}
  {P : Counter S σ} {M : Machine I}
  {I' D' σ' : Type} [AddCommGroup D'] [Finite σ'] {R' : Roster} {S' : Wall.Shape R'}
  {Q : Counter S' σ'} {M' : Machine I'}

variable {b : Berth M D P} {L : Lab P.ι} {n : ℕ}

namespace Apron

variable (u : b.Apron L n) (x : b.Coin)

include u

lemma safe : (Route.id _).Safe L P.cone :=
  (Route.Enters.of_maps (fun _ e => u.tube e)).toSafe

@[implicit_reducible]
def home (x : b.Coin) (L : Lab P.ι) : Venue L where
  C := x.till.home.C
  P := ⟨x.till.home.P.price,x.till.home.P.χ⟩

variable [CastLaw]

lemma studio : b.B.studio.Valid L n := u.polished.valid

variable [CanvasLaw]

lemma fee {Y : Mint b.B.reader.heart} (y : Y.Good 1) :
    b.B.test.Feasible Y.metal.C :=
  (u.studio.priced y).feasible

lemma lobbyReady : (b.lobby L).Ready := u.studio.ready

lemma lobbyStaff (m) : ((b.lobby L).sec m).Staffed :=
  Venue.staffed (u.studio.bench m)

omit [CastLaw] in
lemma staff [ReliefAPI] : x.till.home.Staffed :=
  Venue.staffed (u.on.handshake.bench _ x.good.metal.complete)

omit [CastLaw] in
lemma validCoin [Test.PushLaw] [Test.SlabLaw] [ReliefAPI] [SquareAPI] [CureAPI]
    [Price.InitialAPI] [TillLaw] :
    x.till.Valid n :=
  (Counter.FullBond.covenant u.paid u.polished.rich).valid _ x.good.metal.complete

abbrev look (L : Lab P.ι) (m : Seal.Mode) :
    ((b.lobby L).sec m).C ⟶ x.till.home.C :=
  b.B.studio.look x.mint L m

lemma clean (m) :
    ((b.lobby L).sec m).Leg x.till.home L (.id _) (.id _) (look x L m) 1 := by
  change ((b.lobby L).sec m).Leg (home x P.cone) _ _ _ _ _
  rw [← u.on.cone]
  exact fun _ hz => (u.studio.passport m x.good).quotes hz

lemma shows (m) :
    Nonempty (((b.lobby L).gen m).post (look x L m).h ≅ x.seed) := by
  exact (u.studio.look m x.good).gen

variable [SparkLaw]

omit [CastLaw] [CanvasLaw] in
lemma spark (d : P.E) : b.B.Spark x.mint x.feasible
    (u.on.tilt d) (P.desk.v d) (x.till.mark d) := by
  simp only [Counter.Covenant.cash, Berth.relief]
  exact (SparkLaw.spark (B := b.B) u.on.bond u.polished.toStocked x.good x.feasible d :)

omit [CastLaw] [CanvasLaw] in
lemma drive (d : P.E) :
    Drives (Q := b.B.grove.graph) x.till.home (u.on.tilt d)
      x.seed (P.desk.v d) (x.till.mark d) := by
  change Drives (Q := b.B.grove.graph) (home x P.cone) _ _ _ _
  rw [← u.on.cone]
  exact u.spark x d

variable {c : Berth M' D' Q} {K : Lab Q.ι} {k : ℕ} (v : c.Apron K k) (y : c.Coin)
  {f : P.dir.desk.Hom Q.dir.desk} {g : b.B.seeds.Map c.B.seeds} {r : ℝ}
  (a : b.Flight c L K f g r)

include v a

omit [CastLaw] [CanvasLaw] in
lemma along (d : P.E) :
    Drives (Q := b.B.grove.graph) y.till.home (u.on.tilt d)
      (y.seed.pre g) (f.route.vec (P.dir.desk.v d)) (y.till.mark (f.depth d)) := by
  obtain ⟨i,j,rfl,h⟩ := a.gangway
  rw [← f.v]
  exact (v.drive y _).reindex i j
    (turnbill_eq b.bill c.bill _ _ f.depth _ h d)

variable [BookLaw] [ReliefAPI] [SealLaw] [Price.InitialAPI] [PackLaw] [Test.RFLaw]

omit [SparkLaw] in
lemma manifest (m : Seal.Mode) :
    y.till.Manifest (b.lobby L) m f.route (y.seed.pre g) r where
  finite := u.polished.rich.finite
  ready := u.lobbyReady
  direction := ⟨a.zero, a.safe.comp u.safe⟩
  sold := by
    let m' := Seal.Mode.finite
    have := u.polished.rich.finite
    have bought := a.link.some.sold u.polished v.polished m m' a.apron
    have lic := (v.lobbyStaff m').license a.apron
    have lic' := (v.staff y).license (a.safe.comp u.safe)
    have post := (u.lobbyReady.soldAt_leg lic lic' ((v.clean y m').restrict a.apron)).mp bought
    rw [mul_one] at post
    exact post.of_iso (Graph.Rep.isoPre (v.shows y m').some g)

variable [EngravingLaw] [PlayLaw]

lemma bridge : x.till.Bridge y.till L f x.seed (y.seed.pre g) r where
  zero := a.zero
  safe := a.safe
  legs := by
    let m := Seal.Mode.finite
    obtain ⟨G,t⟩ := (u.manifest v y a m).sold
    have := u.polished.rich.finite
    have lic : y.till.home.License L f.route := (v.staff y).license (a.safe.comp u.safe)
    let F := look x L m
    let V := (b.lobby L).sec m
    have pool : x.till.Cross V F y.till f G := by
      intro d
      obtain ⟨w,h⟩ := (u.spark x d).thrust u.studio x.good m
      obtain ⟨w',k⟩ := h.cross u.studio lic t (u.along v y a d)
      exact ⟨w,w',h.square u.studio x.good (u.spark x d),k⟩
    refine ⟨V,(b.lobby L).gen m,F,G,
      ⟨u.lobbyStaff m,u.tube,u.clean x m,?_⟩,
      Venue.Leg.of_shows (u.lobbyStaff m) lic.staffed t.shows,pool,u.shows x m,t.gen⟩
    intro d
    obtain ⟨w,_,k,_⟩ := pool d
    exact ⟨w,k⟩

end Apron

theorem hangarLaw [CanvasLaw] [CastLaw] [ReliefAPI] [SparkLaw] [PlayLaw]
  [BookLaw] [EngravingLaw] [Test.PushLaw] [Test.SlabLaw]
  [SquareAPI] [CureAPI] [Price.InitialAPI] [TillLaw]
  [PackLaw] [Test.RFLaw] [SealLaw] : HangarLaw where
  flights u := {
    ready := u.lobbyReady
    staffed := u.lobbyStaff
    feasible := u.fee
    equipped := fun x =>
      (Counter.FullBond.covenant u.paid u.polished.rich).equipped _ x.good.metal.complete
    valid := fun x => u.validCoin x
    flies := fun v => fun a y => ⟨u.manifest v y a, fun x => u.bridge x v y a⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
