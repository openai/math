module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Spine.Wind
public import OAI.NumberTheory.Langlands.WireSys.Crystal

/-!
Blowing a wind from global specializations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open scoped Ac

open Filter WireSys

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  (x : Costume E S) (v : x.View)

/-- Active system on global wires. -/
abbrev pane := (x.a.port v).pull x.wire

/-- Spine when global wires are bijective. -/
@[instance_reducible]
def spine (hx : Function.Bijective x.wire.toAF.obj) : x.Spine where
  C := K
  inc := x.wire
  bij := hx
  core := .id K
  through := TFun.TIso.idSeq _

/-- Default spine as a wind target. -/
@[instance_reducible]
def deck : x.Spine where
  C := x.B.N
  inc := .id _
  bij := Function.bijective_id
  core := x.wire
  through := TFun.TIso.seqId _

/-- The two views on global wires agree on cylinders:
the direct view and the one via the default spine. -/
def paneDeck : (x.pane v).Emb (x.deck.seen v x.wire) where
  toHom := RawPP.Hom.id _
  app_cyl Y X p := by
    let t := x.a.port v
    let q : Sb _ := t.cyl (x.wire Y) p
    change (t.pull x.wire).cyl Y p = (t.pull (x.wire.seq (.id _))).cyl Y p
    rw [Porthole.pull_cyl, Porthole.pull_cyl]
    change _ = ((x.eye v).eval.map
      (aid _ ≫ₐ (x.wire.mul X Y).hom)).push q
    rw [Mor.aid_seq]
  rk_app _ := rfl

variable {x v} (hx : Function.Bijective x.wire.toAF.obj)
  {I : Type} {T : Theme I} {y : Yearly E T} {w : ∀ i, (y i).View}
  (U : UFrame I)
  (f : ∀ i, (x.pane v).Spec ((y i).pane (w i)))


/-- From a family of specializations on active systems, make a wind. -/
@[instance_reducible]
def float : (x.spine hx).Wind v (fun i => (y i).deck) w where
  z i := (y i).wire
  square _ := TFun.TIso.idSeq _
  blow := facet U (fun i => ((y i).paneDeck (w i)).spec.comp (f i))

theorem float_valid [RankQuotients.{0}] (hc : Crystal U f) :
    (float hx U f).Valid U :=
  Crystal.valid (f := fun i => ((y i).paneDeck (w i)).spec.comp (f i)) hc

theorem float_guards {r : x.B.S.Region} {d : ∀ i, (y i).B.S.Region}
    (h : ∀ X (p : (x.pane v).sys.pred X), (x.a.ctrl v).Supports r p →
      ∀ᶠ i in U.f, ((y i).a.ctrl (w i)).Supports (d i) ((f i).sp p)) :
    (float hx U f).Guards U r d := by
  intro X p hp
  exact ⟨_, facet_own U f p, h X p hp⟩

private theorem float_align (i : I) (X : K) :
    (((float hx U f).align i).app X).hom = aid ((y i).wire X) := by
  change ((aid _ ≫ₐ aid _) ≫ₐ aid _) = aid _
  simp

theorem float_tracks (X : K) (p : (x.pane v).sys.pred X)
    (q : ∀ i, ((y i).pane (w i)).sys.pred X) :
    (float hx U f).Tracks X p q ↔ (facet U f).rel p q := by
  have eh : ((x.spine hx).through.app X).hom = aid _ := rfl
  simp only [Spine.Wind.Tracks, eh, float_align, AF.map_aid, Mor.aid_pull]
  change (facet U f).rel p (fun i =>
    ((((y i).eye (w i)).eval.map (aid ((y i).wire X))).pull (q i))) ↔ _
  simp only [AF.map_aid, Mor.aid_pull]

end OAI.NumberTheory.Langlands.LatticeModifications.Costume
