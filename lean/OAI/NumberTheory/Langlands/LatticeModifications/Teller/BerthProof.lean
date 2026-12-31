module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.SparkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Throttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Covenant.Equipped

/-!
# Kiosks serve all compatible berth crossings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open _root_.CategoryTheory DG Lab PIT Wall Chord

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

namespace Berth

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

namespace On

variable (u : b.On n)
include u

lemma cone : b.B.test.cone = P.cone := u.bond.accord.cone

/-- The test venue, moved to a lab. -/
@[instance_reducible] def home (a : b.feasible) (L : Lab P.ι) : Venue L where
  C := (b.till a).home.C
  P := ⟨(b.till a).home.P.price,(b.till a).home.P.χ⟩

variable [CanvasLaw] [CastLaw]

omit [CanvasLaw] in
lemma studio : b.B.studio.Valid P.footing.cone n := u.polished.valid

lemma fea : b.feasible :=
  (u.studio.priced (Heart.master _).toGood).feasible

variable [ReliefAPI]

omit [CanvasLaw] [CastLaw] in
lemma handshake : P.Handshake b.B.test b.relief n :=
  u.bond.handshake u.polished.rich

lemma staffed : (b.till u.fea).home.Staffed :=
  Venue.staffed (u.handshake.bench _ (Heart.master _).metal.complete)


omit [ReliefAPI] in
lemma sold [PackLaw] [Test.RFLaw] {J E κ : Type} [AddCommGroup E]
    {N : Machine J} {X : Playbill N E κ}
    {L : Lab κ} {p : Route κ P.ι} {g : X.seeds.Map b.B.seeds} {k r}
    (h : TillLink X b.B g L p r)
    (v : X.Polished L k) (s : p.Safe L P.cone) (m a) :
    (X.scene L).SoldAt m (b.till a).home p (b.seed.pre g) r := by
  change (X.scene L).SoldAt m (home a P.cone) p (b.seed.pre g) r
  rw [← u.cone] at s ⊢
  exact h.shadow v u.polished m (Heart.master _) s

variable [SparkLaw]

abbrev tilt (u : b.On n) := turnbill b.bill u.bond.accord.eff

omit [ReliefAPI] in
lemma spark (d : P.E) :
    b.B.Spark b.mint u.fea (u.tilt d) (P.desk.v d) ((b.till u.fea).mark d) :=
  SparkLaw.spark u.bond u.polished.toStocked (Heart.master _).toGood _ _

omit [ReliefAPI] in
lemma drive (d : P.E) :
    Drives (Q := b.B.grove.graph) (b.till u.fea).home (u.tilt d)
      b.seed (P.desk.v d) ((b.till u.fea).mark d) := by
  change Drives (Q := b.B.grove.graph) (home u.fea P.cone) _ _ _ _
  rw [← u.cone]
  exact u.spark d


variable {I' D' σ' : Type} [AddCommGroup D'] [Finite σ']
    {R' : Roster} {S' : Wall.Shape R'} {Q : Counter S' σ'} {M' : Machine I'} {c : Berth M' D' Q} {k}
    (v : c.On k)
    {f : P.dir.desk.Hom Q.dir.desk} {g : b.B.seeds.Map c.B.seeds}
    (w : b.Gangway c f g)

omit [ReliefAPI] in
include w in
lemma along (d : P.E) :
    Drives (Q := b.B.grove.graph) (c.till v.fea).home (u.tilt d)
      (c.seed.pre g) (f.route.vec (P.dir.desk.v d)) ((c.till v.fea).mark (f.depth d)) := by
  obtain ⟨i,j,rfl,h⟩ := w
  rw [← f.v]
  exact (v.drive _).reindex i j
    (turnbill_eq b.bill c.bill _ _ f.depth _ h d)

variable [PlayLaw] {m : Seal.Mode}

abbrev Strong (u : b.On n) (m : Seal.Mode) (d : P.E) :=
  b.B.Thrust P.footing.cone m (u.tilt d) (P.desk.v d)

omit [ReliefAPI] in
lemma exists_strong (m : Seal.Mode) (d) : ∃ a, u.Strong m d a :=
  (u.spark d).thrust u.studio (Heart.master _).toGood m

variable {A : Scene (orthant σ)} (i : A.seed.Map b.B.seeds)
    {pool : P.E → Collapse.Mark (b.scene.sec m).C}
    (good : ∀ d, u.Strong m d (pool d))

@[instance_reducible] def kiosk
    (pool : P.E → Collapse.Mark (b.scene.sec m).C) :
    A.Kiosk P.dir where
  board := P.footing.cone
  home := b.scene.sec m
  seed := (b.scene.gen m).pre i
  mark := pool


include good

lemma ready [Test.PushLaw] [Test.SlabLaw] :
    (kiosk i pool).Ready := by
  have y := (Heart.master b.B.reader.heart).toGood
  let F := b.B.studio.look b.mint P.footing.cone m
  have backs (d) : (pool d).BacksMap ((b.till u.fea).mark d) F :=
    (good d).square u.studio y (u.spark d)
  refine ⟨‹_›,P.safe_footing,n,b.till u.fea,F,
    u.handshake.ready _ y.metal.complete, ⟨Venue.staffed (u.studio.bench m),
      u.bond.healthy.tube_footing, ?_, fun d => ⟨_,backs d⟩⟩, backs⟩
  change (b.scene.sec m).Leg (home u.fea P.cone) P.footing.cone (.id _) (.id _) F 1
  rw [← u.cone]
  exact fun _ hz => (u.studio.passport m y).quotes hz


variable [BookLaw] [EngravingLaw]

include w in
lemma crosses (r : b.Reaches c f g) (s : f.route.Safe P.dir.cone Q.dir.cone) :
    (kiosk i pool).Crosses f (c.till v.fea) (c.seed.pre (i.comp g)) := by
  have h : (Route.id _).Safe P.footing.cone P.dir.cone :=
    (Route.Enters.of_maps (fun _ e => u.bond.healthy.tube_footing e)).toSafe
  have l : (c.till v.fea).home.License P.footing.cone f.route :=
    v.staffed.license (s.comp h)
  obtain ⟨ρ,G,t⟩ := r m v.fea
  exact ⟨G,ρ,Venue.Leg.of_shows (Venue.staffed (u.studio.bench m)) l.staffed t.shows,
    ⟨Graph.Rep.isoPre t.gen.some i⟩, fun d => (good d).cross u.studio l t (u.along v w d)⟩

omit good
variable [Test.PushLaw] [Test.SlabLaw]

lemma opens : ∃ K, b.Opens i K := by
  choose p k using u.exists_strong .finite
  exact ⟨kiosk i p, u.ready i k, fun v w r s _ => u.crosses v w i k r s⟩


lemma serves [SquareAPI] [CureAPI] [Price.InitialAPI] [TillLaw]
    [PackLaw] [Test.RFLaw] :
    b.Serving n where
  feasible := u.fea
  valid p a := (Counter.FullBond.covenant p u.polished.rich).valid a (Heart.master _).metal.complete
  opens i := u.opens i
  sold h v s m a := u.sold h v s m a

end On
end Berth

theorem berthLaw [CanvasLaw] [CastLaw] [ReliefAPI] [SparkLaw] [PlayLaw]
    [BookLaw] [EngravingLaw] [Test.PushLaw] [Test.SlabLaw]
    [SquareAPI] [CureAPI] [Price.InitialAPI] [TillLaw]
    [PackLaw] [Test.RFLaw] :
    BerthLaw where
  serving h := h.serves

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
