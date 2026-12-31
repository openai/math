module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread.BatchSpread
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tuning

/-!
# Disclosure of a pair of deals under a designated comparison

A Footprint records lifting relations between same-width viewers, intertwining
the deals in specified wire gauges and compatible with a pointed functor on
each axis. If the underlying DG arrows are isomorphisms, the relations
give a paired Spread (viewer assignment with gauges and seed/view comparison
diagrams, intertwining the deals) along the inverse arrows: choose a lift for
each original viewer, and extend the pointed comparison to all spectator wires
using compatibility with scalars (`Flick.clean` and the Encore construction).
This also works for the batched viewers, as Spread extends through batching.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory Currency
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section stage

universe u

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {v w : Currency.Venue.{u} d r} {go go' : AF v.cat.ac w.cat.ac}

variable (v w go) in
/-- All changes in R are realized (simultaneously, with arbitrary
spectators) by viewer comparisons along the same seed comparison. -/
def Unveils (R : ∀ i k, IsoA (F (w.hall.wire i)) (F (v.hall.wire k)) → Prop) : Prop :=
  ∃ s : AI (v.hall.w.seq go) w.hall.w, ∀ {i k δ}, R i k δ →
    ∃ q : AI (v.hall.view k) (go.seq (w.hall.view i)), ∀ a,
      A.wr δ.hom a ≫ₐ ((v.hall.atom k).run a).hom ≫ₐ (q.app _).hom ≫ₐ
        (w.hall.view i).map (s.app a).hom = ((w.hall.atom i).run a).hom

variable {R : ∀ i k, IsoA (F (w.hall.wire i)) (F (v.hall.wire k)) → Prop}

lemma Unveils.spreads (h : Unveils v w go R) (existsLift : ∀ i, ∃ k δ, R i k δ) :
    ∃ p : Spread v w go, ∀ i, R i (p.pick i) (p.gauge i) := by
  obtain ⟨s, h⟩ := h
  choose k δ hδ using existsLift
  choose q hq using fun i => h (hδ i)
  exact ⟨⟨k, δ, s, q, hq⟩, hδ⟩

private lemma redirect (h : Unveils v w go R) (i : AI go go') : Unveils v w go' R := by
  obtain ⟨s, h⟩ := h
  refine ⟨(i.symm.pre v.hall.w).trans s, ?_⟩
  intro j k δ hd
  obtain ⟨q, hq⟩ := h hd
  refine ⟨q.trans (i.post (w.hall.view j)), fun a => ?_⟩
  change _ ≫ₐ _ ≫ₐ (_ ≫ₐ (w.hall.view j).map (i.app _).hom) ≫ₐ
      (w.hall.view j).map ((i.app _).inv ≫ₐ (s.app a).hom) = _
  erw [Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv_seq]
  exact hq a

private lemma realize {m : Matinee v.stage.seed w.stage.seed}
    (t : v.stage.Encore w.stage m)
    (bank : T.Bank r) (gen : Generates (F (tUnit S)))
    (lift : ∀ {i k δ}, R i k δ → v.stage.Illuminates w.stage m k i δ.symm) :
    Unveils v w m.play R := by
  refine ⟨t.all.pre _, ?_⟩
  intro i k δ hd
  obtain ⟨q, hq⟩ := t.illuminates (lift hd) bank gen
  refine ⟨q, fun a => ?_⟩
  erw [hq a, ← Mor.seq_assoc, ← A.wr_seq]
  change A.wr (δ.hom ≫ₐ δ.inv) a ≫ₐ _ = _
  erw [IsoA.hom_inv, Active.wr_aid, Mor.aid_seq]
  rfl

-- Given an Encore on the turned pointing, we get spectator comparison
-- forwards too, compatible with the original pointing on the root.
-- Thus we get spectator compatibility for *specific* viewer comparisons b.
open ActionA in
private lemma forward {C D : TriCat.{0}} {I J : Type*}
    {y : ActionA E S} {z : (regular S).ModData y F}
    {u : Album F C I} {v : Album F D J}
    (m : u.SetUp z d r) (n : v.SetUp z d r)
    {p : Matinee u.seed v.seed} {q : Matinee v.seed u.seed}
    (ret : q.Returns p)
    (t : n.stage.Encore m.stage (n.seated m q)) :
    ∃ s : AI (m.stage.w.seq p.play) n.stage.w,
      ∀ i j (δ : IsoA (F (u.wire i)) (F (v.wire j)))
        (b : AI (u.view i) (p.play.seq (v.view j))),
        (u.read i).hom ≫ₐ (b.app _).hom ≫ₐ (v.view j).map p.atSeat.hom =
            δ.hom ≫ₐ (v.read j).hom →
        ∀ a, (m.stage.run i a).hom ≫ₐ (b.app _).hom ≫ₐ (v.view j).map (s.app a).hom =
          A.wr δ.hom a ≫ₐ (n.stage.run j a).hom := by
  obtain ⟨_, e, he⟩ := ret
  let s : AI (m.stage.cast.seq p.play) n.stage.cast :=
    (t.all.symm.post p.play).trans (e.pre n.stage.cast)
  have seat :
      (s.app (Pocket.unit d r)).hom ≫ₐ n.chair.hom =
        p.play.map m.chair.hom ≫ₐ p.atSeat.hom := by
    change (p.play.map (t.all.app _).inv ≫ₐ _) ≫ₐ _ = _
    have nat : (e.app n.stage.seed).hom ≫ₐ n.chair.hom =
        p.play.map (q.play.map n.chair.hom) ≫ₐ (e.app v.seed).hom :=
      (e.natural n.chair.hom).symm
    erw [t.seat, Mor.seq_assoc, nat, ← he, ← Mor.seq_assoc (p.play.map (q.play.map _)),
      ← p.play.map_seq]
    have h0 : q.play.map n.chair.hom ≫ₐ q.atSeat.hom =
        (n.seated m q).atSeat.hom ≫ₐ m.chair.hom := by
      change _ = ((_ ≫ₐ _) ≫ₐ m.chair.inv) ≫ₐ m.chair.hom
      erw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
      rfl
    erw [h0, ← Mor.seq_assoc, ← p.play.map_seq, IsoA.inv_hom_seq]
  refine ⟨s.pre _, ?_⟩
  intro i j δ b h
  refine m.stage.wire_formula n.stage
    ((b.pre m.stage.cast).trans (s.post (v.view j))).hom δ.hom ?_ m.shared.bank m.shared.gen
  apply ((v.view j).iso n.chair).hom_isIso.cancel_right.mp
  change (_ ≫ₐ (b.app _).hom ≫ₐ (v.view j).map (s.app _).hom) ≫ₐ (v.view j).map _ =
    (_ ≫ₐ _) ≫ₐ (v.view j).map _
  have nat : (b.app _).hom ≫ₐ (v.view j).map (p.play.map m.chair.hom) =
      (u.view i).map m.chair.hom ≫ₐ (b.app _).hom := (b.natural m.chair.hom).symm
  erw [Mor.seq_assoc, Mor.seq_assoc (b.app _).hom, ← AF.map_seq, seat, AF.map_seq,
    ← Mor.seq_assoc (b.app _).hom, nat, Mor.seq_assoc _ (b.app _).hom,
    ← Mor.seq_assoc, m.chair_eq, Mor.seq_assoc δ.hom, n.chair_eq]
  exact h

end stage

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {c : Seal.Mode}
  {F G F' G' : Face} {m n : f.records I}
  {u v u' v' : Qty → Prop} {Z : Type}
variable (x : Bare e F m c u) (y : Bare e G m c v)
  (X : Bare e F' n c u') (Y : Bare e G' n c v')

abbrev gallery : Currency.Venue e.d (f.zone U) where
  cat := x.O.C
  peel := e.shared.peel
  ix := x.Eye
  stage := x.setup.stage

variable {x y X Y}
    {gx : x.O.venue.C ⟶ X.O.venue.C} {gy : y.O.venue.C ⟶ Y.O.venue.C}
    [IsIso gx] [IsIso gy]

private def path {C D : DGCat.{0}} [Stable C] [Stable D]
    {x : C.triCat.ac} {y : D.triCat.ac} {a : Matinee x y} {q : C ⟶ D}
    (h : Directs a q) : AI a.play (acFunctor q.h) where
  app b := acIso (h.some.app (C.triCat.unpack b))
  natural f := h.some.hom.naturality f.untri

omit [IsIso gx] in
private lemma has_kept (p : EyeLift x X gx) (i) : ∃ k δ, p.keeps i k δ := by
  obtain ⟨k, hk⟩ := p.present i
  obtain ⟨δ, hδ⟩ := p.lift i k hk
  exact ⟨k, δ, hδ⟩

private lemma turn (R : ∀ i k, EyeChange x X i k → Prop) (p : Flick x.O X.O gx)
    (glows : ∀ i k δ, R i k δ → p.Glow x.lens X.lens i k δ)
    (covers : ∀ i, ∃ k δ, R i k δ) :
    ∃ q : Flick X.O x.O (inv gx),
      q.reel.Returns p.reel ∧
      (∀ i k δ, R i k δ → q.Glow X.lens x.lens k i δ.symm) ∧
      Nonempty (X.setup.stage.Encore x.setup.stage (X.setup.seated x.setup q.reel)) := by
  obtain ⟨q, ret⟩ := p.turn
  have glow i k δ (h : R i k δ) : q.Glow X.lens x.lens k i δ.symm :=
    Album.Glows.back
      (v := X.lens.album X.scope) (u := x.lens.album x.scope) (a := p.reel)
      (i := i) (j := k) (δ := δ) (b := q.reel)
      (glows i k δ h) ret
  exact ⟨q, ret, glow, X.setup.encore x.setup fun i => by
    obtain ⟨k, δ, h⟩ := covers i
    exact ⟨k, δ.symm, glow i k δ h, Flick.clean (r := X.lens) (s := x.lens)
      (p := q) (i := k) (j := i) (δ := δ.symm) e
      X.finder.sharp x.finder.sharp (glow i k δ h)⟩⟩

theorem EyeLift.unveils (p : EyeLift x X gx) :
    Unveils (gallery X) (gallery x) (acFunctor (inv gx).h) p.keeps := by
  obtain ⟨q, _, glow, ⟨t⟩⟩ :=
    turn p.keeps p.flick (fun _ _ δ => p.glow (δ := δ)) (has_kept p)
  refine redirect (realize t e.shared.bank e.shared.gen ?_) ?_
  · intro i k δ h
    exact X.setup.illuminated x.setup
      (i := k) (j := i) (δ := δ.symm) (a := q.reel) (glow i k δ h)
  · exact path q.directs

theorem Footprint.disclose {d : Deal x.hall y.hall Z} {D : Deal X.hall Y.hall Z}
    (h : Footprint x y X Y gx gy d D) :
    ∃ (p : Spread (gallery X).batch (gallery x).batch (acFunctor (inv gx).h))
      (q : Spread (gallery Y).batch (gallery y).batch (acFunctor (inv gy).h)),
      p.Paired q D.batch d.batch := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨s, hs⟩ := p.unveils.spreads (has_kept p)
  obtain ⟨t, ht⟩ := q.unveils.spreads (has_kept q)
  have pair : s.Paired t D d := {
    test i j := (h (hs i) (ht j)).2
    mass i j := (h (hs i) (ht j)).1
  }
  exact ⟨_, _, pair.batch e.shared.scale.exact⟩

/-- A criterion to extend specific viewer comparisons to spectator squares.
We need a glow mate for each original Eye (here encoded via R), not necessarily
for each Eye of X. -/
theorem extend_viewers
    (R : ∀ i k, EyeChange x X i k → Prop) (p : Flick x.O X.O gx)
    (glows : ∀ i k δ, R i k δ → p.Glow x.lens X.lens i k δ)
    (covers : ∀ i, ∃ k δ, R i k δ) :
    ∃ s : AI (x.hall.w.seq p.reel.play) X.hall.w,
      ∀ i j (δ : EyeChange x X i j)
        (b : AI (x.hall.view i) (p.reel.play.seq (X.hall.view j))),
        ((x.lens.album x.scope).read i).hom ≫ₐ (b.app _).hom ≫ₐ
            (X.hall.view j).map p.reel.atSeat.hom =
          δ.hom ≫ₐ ((X.lens.album X.scope).read j).hom →
        ∀ a, ((x.hall.atom i).run a).hom ≫ₐ (b.app _).hom ≫ₐ
            (X.hall.view j).map (s.app a).hom =
          e.A.wr δ.hom a ≫ₐ ((X.hall.atom j).run a).hom := by
  obtain ⟨q, ret, _, ⟨t⟩⟩ := turn R p glows covers
  exact forward x.setup X.setup (p := p.reel) (q := q.reel) ret t

end OAI.NumberTheory.Langlands.LatticeModifications.Single
