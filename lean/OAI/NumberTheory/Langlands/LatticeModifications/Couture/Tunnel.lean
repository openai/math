module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus

/-!
# Reading the stock tunnel on horizontal moves

At any *baked* angle of a horizontal move, the lens sees the
active specialization of the stock itself. More precisely:

* the active leg is the amplification lift on the stock;
* the lens relation on core arrows through the horizontal outfits
  says exactly that the active leg takes the first stock graph to
  within limiting distance zero of the second.

This is at the angle frame, not convergence on the entire era.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open scoped Ac
open WireSys Emission Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (h : Hallway M g)


private lemma graph_range {A D : Ac.{0}} [Abel D] (f : AF A D)
    {X Y : A} (a : Mor (f X) (f Y)) :
    (aid (f X) ≫ₐ f.map bip.inl + a ≫ₐ f.map bip.inr).range = f.graphSb a := by
  apply Sb.ext
  refine (f.forall_pair _).mpr fun x y => ?_
  rw [Mor.mem_range, AF.pair_mem_graphSb]
  simp
  change (∃ z, f.pair z (a z) = f.pair x y) ↔ _
  simp

variable (d : RankDress X.op M) (e : RankDress Y.op M)
  {A D : B.N.op}

abbrev RankDress.tunnelMap := d.m.wire.toAF.seq d.console.w.F

abbrev RankDress.node (a : Mor (d.tunnelMap A) (d.tunnelMap D)) :
    d.sys.pred (bip A D) :=
  d.tunnelMap.graphSb a

variable [Reamp.{0}]

lemma Hallway.costume_range (a : Mor (d.tunnelMap A) (d.tunnelMap D)) :
    (h.actor (h.look d)).range () ((h.actor (h.look d)).pair (aid _) a) =
      d.node a :=
  graph_range d.tunnelMap a

abbrev tunnel (p : X.Spec Y) : d.sys.Spec e.sys :=
  d.full.liftSpec e.amp p.op

lemma Hallway.leg_stock (p : X.Spec Y) (x : d.sys.pred A) :
    ((h.look e).leg d p).sp x = (tunnel d e p).sp x := by
  obtain ⟨i, y, rfl⟩ := d.full x
  rw [tunnel, Amplifier.liftSpec_close]
  exact Amplifier.liftSpec_close d.direct_full e.direct p.op i y

/-- Clearance of two stock arrows on an angle. -/
abbrev TunnelClears (V : UFrame J) (p : J → X.Spec Y)
    (a : Mor (d.tunnelMap A) (d.tunnelMap D))
    (b : J → Mor (e.tunnelMap A) (e.tunnelMap D)) : Prop :=
  (facet V (fun j => tunnel d e (p j))).rel (d.node a) (fun j => e.node (b j))

namespace Hallway

theorem follows_tunnel (p : J → X.Spec Y)
    (x : Mor (d.tunnelMap A) (d.tunnelMap D))
    (y : J → Mor (e.tunnelMap A) (e.tunnelMap D)) :
    (h.tour d V (fun _ => h.look e) p).Follows
      ((h.actor (h.look d)).pair (aid _) x)
      (fun j => (h.actor (h.look e)).pair (aid _) (y j)) ↔
    TunnelClears d e V p x y := by
  let a := h.actor (h.look d)
  let c := h.actor (h.look e)
  change (h.tour d V _ p).wind.Tracks _ (a.range () (a.pair (aid _) x))
    (fun j => c.range () (c.pair (aid _) (y j))) ↔ _
  unfold a c
  simp only [costume_range]
  erw [tour_tracks]
  change Tendsto (fun j => dist (((h.look e).leg d (p j)).sp (d.node x)) (e.node (y j)))
    V.f (nhds 0) ↔ _
  simp only [leg_stock]
  rfl

variable {h d e} [Serre.Available.{0}]

/-- At any admitted day of this baked angle, core-arrow lens relation
is stock graph clearance. At the same foot, `bake.printed.ticket`
also gives `.closed`, `.free`, and `.issues₂` (issuance for any
Guard). -/
lemma Baked.rel_tunnel {p : J → X.Spec Y}
    (bake : h.Baked d V (fun _ => h.look e) p)
    {m n} (ok : (h.coil d V (fun _ => h.look e) p).day.accepts m n)
    (x : Mor (d.tunnelMap A) (d.tunnelMap D))
    (y : J → Mor (e.tunnelMap A) (e.tunnelMap D)) :
    let φ := (h.coil d V (fun _ => h.look e) p).day.foot m n ok
    φ.lens.Rel (φ.src.cross A) (φ.src.cross D) x y ↔ TunnelClears d e V p x y :=
  ((bake.printed.ticket _ _ ok).rel_iff ..).trans (h.follows_tunnel d e p x y)

/-- Issuance in an arbitrary bank of the horizontal store. -/
lemma Baked.issues {p : J → X.Spec Y}
    (bake : h.Baked d V (fun _ => h.look e) p)
    {m n} (ok : (h.coil d V (fun _ => h.look e) p).day.accepts m n)
    {r : Ω.Region} (b : Ω.Bank r) :
    ((h.coil d V (fun _ => h.look e) p).day.foot m n ok).lens.Issues₂ r (fun _ => r) :=
  (bake.printed.ticket _ _ ok).issues₂
    (d.course_guards _ _ _ _ _ _ _ _ (Eventually.of_forall fun _ => show r ≤ r from le_rfl))
    (Eventually.of_forall fun _ => b)

end Hallway
end OAI.NumberTheory.Langlands.LatticeModifications.Couture
