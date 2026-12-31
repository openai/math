module

public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.RollCall
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ReclaimIdle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Sweeper testing instrument
-/

@[expose] public section

open _root_.CategoryTheory DG PIT Emission Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}]

/-- Testing environment; Age also external. -/
structure Nest (K : Ac.{0}) [Tensor K] (T : Theme I) (L : Type) [SmallCategory L] where
  x : Years K T
  U : UFrame I
  m : T.Records
  F : Face
  ruler : Ruler (x.machine m) Idle L
  high : Filter L

namespace Nest

variable (n : Nest K T L)

abbrev M := n.x.machine n.m
abbrev H : Hedge n.M := n.x.garden n.U n.F n.m
abbrev v : Viewer n.M := n.x.viewer n.m
abbrev raw := Raw n.H n.v
abbrev venue := n.x.venue n.U .direct n.F n.m
abbrev prices := fun z : n.F.cone.tube => n.venue.P.price z
abbrev j : Enh (cpx n.raw) n.venue.C := n.x.matrix n.U n.F n.m
abbrev bill : Playbill n.M Idle n.F := (n.x.stage n.U).bill n.F n.m
abbrev g : n.bill.seeds.Rep n.venue.C.Obj := (n.x.scene n.U n.F n.m).gen .direct
abbrev e : Edict n.M Idle n.F := n.x.edict n.m n.U n.F
abbrev st := n.m.station n.U n.F
abbrev stamp := n.bill.stamp
abbrev abacus := Abacus.mk n.stamp n.ruler
abbrev roll := n.abacus.roll n.bill
abbrev batch := n.ruler.reel.packet

abbrev path : n.H.grove.graph.Map n.bill.seeds :=
  Graph.row _ _ (0 : Idle)

abbrev node (a : n.raw) := n.path.obj (index a)

/-- Plate used to evaluate actions on this cell at high exponents. -/
abbrev tile (a : n.raw) (u : L) : PIT.Batch n.M.N :=
  (n.stamp.batch.mul a.box).mul (n.batch u)

def parcelMX (u : L) {a b : PIT.Batch n.M.N} (f : MX n.M a b) :=
  (f.wl n.stamp.batch).wr (n.batch u)

/-- Detection + stock hypotheses for reading and lot checks. -/
structure Valid : Prop where
  accept : n.ruler.Accepts n.e
  hinge : Hinged n.H n.v
  signal : ∃ r : Scan n.g n.roll, Crow.Shows r n.high
  bight : Bight n.prices n.g
  stocked : ∃ b, n.bill.Stocked b
  card {x t} : Swarm n.st x t → CardOK n.U n.v t

namespace Valid
variable {n : Nest K T L} (h : n.Valid)

include h

def scan : Scan n.g n.roll := h.signal.choose

lemma shows : Crow.Shows h.scan n.high :=
  h.signal.choose_spec

lemma live (i) : ∀ᶠ u in n.high, n.roll.live i u := h.shows.live i

lemma setup : n.bill.Setup := h.stocked.choose_spec.toSetup

abbrev packet (u : L) : n.e.Packet := n.ruler.packet n.e h.accept u

end Valid
end Nest

end

/-!
## Reading raw in the nest
-/

@[expose] public section

open _root_.CategoryTheory DG PIT Emission Supply Filter

namespace Nest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

/-- Whisker with stamp and ruler, then postmark. On postings tracks raw realization at high. -/
def letter : Letter n.path n.roll n.v :=
  fun a b f u => postmark (p := n.tile a u) (q := n.tile b u) n.U n.v (n.parcelMX u f)

namespace Valid
variable {n : Nest K T L} (h : n.Valid)
include h

lemma basic : n.e.Basic := h.stocked.choose_spec.basic

lemma plateOK (i : n.bill.seeds.Obj) {u} (live : n.roll.live i u) :
    CardOK n.U n.v (n.abacus.plate n.bill i u).box := by
  have p := n.e.packet_parcel (h.packet u)
  have lit := (h.setup.context i).lit (h := n.e.head) p (h.setup.use i (h.packet u)) live
  exact h.card (lit.valuable le_rfl h.basic.heading).swarm

lemma tileOK (a : n.raw) : ∀ᶠ u in n.high, CardOK n.U n.v (n.tile a u) :=
  (h.live (n.node a)).mono fun _ live => h.plateOK (n.node a) live

lemma address : LetterOK n.path n.roll n.high n.letter where
  flood_eq a b {f g} eq := .of_forall fun u =>
    postmark_congr <| eq.mono fun _ hi => by
      unfold parcelMX
      rw [flood_wr, flood_wr, flood_wl, flood_wl, hi]
  stroke _ _ _ := .of_forall fun _ => rfl
  id a := (h.tileOK a).mono fun _ ok => by
    dsimp only [letter, parcelMX]
    rw [MX.wl_id, MX.wr_id]
    exact postmark_id ok
  zero _ _ := .of_forall fun _ => by
    dsimp only [letter, parcelMX]
    rw [MX.wl_zero, MX.wr_zero]
    exact postmark_zero
  add _ _ _ _ := .of_forall fun _ => by
    dsimp only [letter, parcelMX]
    rw [MX.wl_add, MX.wr_add]
    exact postmark_add _ _
  seq a b c _ _ := by
    filter_upwards [h.tileOK a, h.tileOK b, h.tileOK c] with u A B C
    dsimp only [letter, parcelMX]
    rw [MX.wl_seq, MX.wr_seq]
    exact postmark_seq A B C _ _

lemma read [MoritaLaw] : ReadsRaw (n.g.pre n.path) n.j := by
  exact Classical.epsilon_spec (ReadsRaw.exists_read (x := n.g.pre n.path) h.hinge
    (fun a b => h.bight.noNeg (n.path.obj a) (n.path.obj b))
    (h.address.verified h.shows.toDetects h.hinge))

omit h [Serre.Available] in
lemma shoot_id (a : Grain n.M.N) :
    (Shoot.id n.M a).mx = MX.id _ _ := by
  funext i j
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  exact (Mat.id_same (n.M.R i) (n.M.bench i).A (a.box i) ()).symm

lemma idle (a : n.bill.grove.V) (k) (e : (relief n.bill.edict.head.eff).edge k k)
    {u} (b : n.roll.live (a,k) u) :
    n.roll.stroke (.vertical a e) u = 𝟙 _ := by
  have mx : n.abacus.stroke n.bill (.vertical a e) u = MX.id _ _ := by
    change (((Shoot.id n.M (n.bill.grove.grain a)).mx.wl n.stamp.batch).wr (n.batch u))
      = MX.id n.M (((n.stamp.batch.mul _).mul (n.batch u)))
    rw [shoot_id, MX.wl_id, MX.wr_id]
  exact (congrArg (postmark n.U n.v) mx).trans (postmark_id (h.plateOK _ b))

omit h [Serre.Available] in
private lemma calm {C A : Type} [SmallCategory C] [SmallCategory A] [Preadditive C]
    [Preadditive A] {G H : Graph} {x : (G.box H).Rep C} {R : Roll (G.box H) L A}
    {s : Scan x R} {l : Filter L} (t : s.Detects l)
    (ok : ∀ a k (e : H.edge k k) u, R.live (a,k) u → R.stroke (.vertical a e) u = 𝟙 _) :
    RestEdge x := by
  intro a k e
  apply t.eq
  filter_upwards [t.live (a,k)] with u b
  have z := t.stroke (.vertical a e) b b
  rw [ok a k e _ b] at z
  exact ⟨_, z, t.refl b⟩

lemma rest : RestEdge n.g :=
  calm h.shows.toDetects (fun a k e u => h.idle a k e (u := u))

end Valid
end Nest

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
