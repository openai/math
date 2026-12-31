module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Bake
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Shunt

/-!
# Coherence of horizontal moves

No exact composite identity between year functors is needed. On
licensed angles the geometric triangle test suffices, and similarly
for reindexings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter Rush

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y Z : WireSys B.N} [Reamp.{0}]
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z' : UFrame K}
variable [Serre.Available.{0}]
variable {h : Hallway M g} {d : RankDress X.op M}
  {w : J → Look M Y} {p : Route I J X Y} {b : U.Branch V}

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'} {b' : U'.Branch V'}
variable {u : I' → I} {v : J' → J}

theorem Done.chains
    {e : RankDress Y.op M} {c : V.Branch Z'} {q : Route J K Y Z} {r : Route I K X Z}
    {w : K → Look M Z}
    (f : h.Done d b (fun _ => h.look e) p)
    (g : h.Done e c w q)
    (k : h.Done d (b.trans c) w r)
    (t : Fuze.Triangle b c p q r) :
    (h.shift d b (fun _ => h.look e) p).Chains (h.shift e c w q)
      (h.shift d (b.trans c) w r) := by
  filter_upwards [f, b.eventually_iff.mp g, k, t.law,
    (Route.triangle h d e w t).law] with i fi gi ki passive active
  refine fi.printed.chains (g' := fun j => h.tour e (c.over j) w (q j))
    (gi.mono fun _ hg => hg.printed) ki.printed (fun _ a b c => passive _ a b c) ?_
  intro _ _ _ _ _ fst snd
  refine (tour_tracks ..).mpr (active _ _ _ _ ((tour_tracks ..).mp fst) ?_)
  exact snd.mono fun _ hj => (tour_tracks ..).mp hj

omit [Reamp] [Serre.Available] in
private theorem of_tracks
    {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {X : Script} {Y : Theme J}
    {x : Costume E X} {vx : x.View} {y : Costume.Yearly E Y}
    {wy : ∀ j, (y j).View}
    {t : x.Tour vx y wy}
    {z : x.Tour vx (y.replay v) (fun j => wy (v j))}
    (a : ∀ A p q, t.wind.Tracks A p q → z.wind.Tracks A p (fun j => q (v j))) :
    t.Flows v z := fun _ _ _ _ l => a _ _ _ l

private theorem angleFeeds {p : J → X.Spec Y} {q : J' → X.Spec Y}
    (x : h.Baked d V w p) (y : h.Baked d V' (w ∘ v) q)
    (passive : ∀ A (x : X.pred A) z, (facet V p).rel x z →
      (facet V' q).rel x (fun j => z (v j)))
    (active : ∀ A (x : d.port.sys.pred A) z,
      (facet V (fun j => (w j).leg d (p j))).rel x z →
      (facet V' (fun j => (w (v j)).leg d (q j))).rel x (fun j => z (v j))) :
    (h.coil d V w p).Feeds v (h.coil d V' (w ∘ v) q) := by
  refine @Costume.Tour.Printed.feeds _ _ _ _ _ V V' _ _ _ _ _ _
    (h.tour d V w p) v _ (h.tour d V' (w ∘ v) q) x.printed y.printed ?_ ?_
  · exact fun _ a b => passive _ a b
  refine of_tracks ?_
  intro A a z l
  exact (h.tour_tracks d (w ∘ v) q).mpr (active A a z ((tour_tracks ..).mp l))

/-- A sampling criterion. The year-sampling map need not send the
new era test onto the old one: even the original angles it chooses
are licensed via the twin crystal law. -/
theorem Done.feeds [RankQuotients.{0}] [TicketKit] {p' : Route I' J' X Y}
    (f : h.Done d b' (w ∘ v) p')
    (a : g.costumer.On)
    (x : h.Keyed (h.look d))
    (y : ∀ j, h.Keyed (w j))
    (t : Fuze.Twin b b' u v p p') :
    (h.shift d b w p).Feeds u v (h.shift d b' (w ∘ v) p') where
  bridges := t.bridges
  feeds := by
    filter_upwards [f, (Route.twin_clear t).mp f.clear, t.law,
      (Route.twin d w t).law] with i fi ci passive active
    exact angleFeeds (baked a x (Eventually.of_forall y) ci) fi passive active

theorem Baked.feeds {p : J → X.Spec Y} {q : J' → X.Spec Y}
    (x : h.Baked d V w p) (y : h.Baked d V' (w ∘ v) q)
    (t : Tendsto v V'.f V.f) (r : p ∘ v =ᶠ[V'.f] q) :
    (h.coil d V w p).Feeds v (h.coil d V' (w ∘ v) q) := by
  refine angleFeeds x y ?_ ?_
  · intro A a z h
    refine Tendsto.congr' ?_ (facet_reindex h t)
    filter_upwards [r] with j hj
    rw [← hj]
    rfl
  · intro A a z h
    refine Tendsto.congr' ?_ (facet_reindex h t)
    filter_upwards [r] with j hj
    rw [← hj]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem Done.trivial {p : Route I J X X}
    (f : h.Done d b (fun _ => h.look d) p)
    (s : ∀ i j A (x : X.pred A), (p i j).sp x = x) :
    (h.shift d b (fun _ => h.look d) p).Trivial := by
  refine Costume.shift_trivial
    (x := fun _ => h.actor (h.look d)) (v := fun _ => (h.look d).v)
    (g := fun i => h.tour d (b.over i) (fun _ => h.look d) (p i))
    (f.mono fun _ e => e.printed) ?_ ?_
  · refine Eventually.of_forall fun i a x => ?_
    change Tendsto (fun j => dist ((p i j).sp (x i)) (x (b.base j))) (b.over i).f (nhds 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [b.back i] with j hj
    rw [s, hj, dist_self]
  · refine Eventually.of_forall fun i A B x => ?_
    let cut (i) : d.port.sys.pred B :=
      (h.actor (h.look d)).range (h.look d).v (x i)
    refine (h.tour_tracks (x := cut i) (y := fun j => cut (b.base j)) d
      (fun _ => h.look d) (p i)).mpr ?_
    change Tendsto (fun j => dist (((h.look d).leg d (p i j)).sp (cut i)) (cut (b.base j)))
      (b.over i).f (nhds 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [b.back i] with j hj
    rw [Route.leg_self _ _ (s i j), hj, dist_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
