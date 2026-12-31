module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Floe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Selection
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Pixels of the floe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

open GD

private lemma crane {U V : Space R.k} {l : ℕ∞} {q : U ⟶ S.inputs}
    {r : V ⟶ S.inputs} {P : Reframe l q} {Q : Reframe l r}
    {j : U ⟶ V} (h : P.Equivariant Q j) :
    h.map.Cart := by
  apply isPullback_of_app h.map.square_src
  · intro A a b e k
    refine Reframe.Arrow.ext k ?_
    have eq := congrArg Reframe.Arrow.actor e
    exact (Actor.lower_refl _).symm.trans (eq.trans (Actor.lower_refl _))
  · rintro A ⟨y,a,v⟩ x (e : y = _)
    subst y
    rw [h.inputs] at v
    exact ⟨⟨_,_,v⟩,Reframe.Arrow.ext rfl (Actor.lower_refl _),rfl⟩

private lemma stream_zero (M : S.FlightBoard A) :
    stream M (fun _ => 0) = fun _ => 0 := by
  apply row_ext; intro i
  rw [stream,row_lace]
  exact Matrix.mulVec_zero _

variable {X} (b : Bridge X)
variable [ChartDimAPI R.k] (w : Floe X)

def shard (s : X.farm.special.gd.Pixel) : b.deck.special.gd.Pixel where
  set := ptMap w.gp '' s.set
  closed := w.gp_closed.pt.isClosedMap _ s.closed
  stable := by
    have e : X.farm.special.act.Equivariant b.act w.gp := by
      refine Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => ?_)
      exact Subtype.ext (Prod.ext rfl (stream_zero _).symm)
    exact (crane e).image s.stable

variable (t : b.deck.special.gd.Pixel)

abbrev grain := t.inc ≫ snowProj X

abbrev grainMap : GD.Map t.gd X.farm.special.gd (grain b t) :=
  t.map.trans b.cool.map

structure Crystal : Prop where
  onGP : t.set ⊆ Set.range (ptMap w.gp)
  whole : ∀ p, p ∈ t.set → ∃ T ∈ irreducibleComponents _, p ∈ T ∧ T ⊆ t.set
  fresh : X.farm.special.gd.Airy
  proper : PQPProper X.farm.special.map

lemma shard_crystal (s : X.farm.special.gd.Pixel)
    (air : X.farm.special.gd.Airy) (prop : PQPProper X.farm.special.map)
    (hs : ∀ p, p ∈ s.set → ∃ T ∈ irreducibleComponents _, p ∈ T ∧ T ⊆ s.set) :
    Crystal b w (shard b w s) := by
  refine ⟨Set.image_subset_range .., ?_, air,prop⟩
  have := w.sp.quasiSober
  have := w.cube.quasiSober
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨T,h,m,su⟩ := hs p hp
  obtain ⟨q,hq⟩ := QuasiSober.sober h.1 (isClosed_of_mem_irreducibleComponents _ h)
  have e := hq.def
  rw [← e] at h
  refine ⟨_, (pt_isMin_iff (X:=ice X)).mp (w.gp_min (pt_isMin_iff.mpr h)),
    specializes_iff_mem_closure.mp ((hq.specializes m).map (continuous_ptMap _)),
    closure_minimal (Set.singleton_subset_iff.mpr ⟨q,su hq.mem,rfl⟩) (shard b w s).closed⟩

namespace Crystal
variable {b w t} (a : Crystal b w t)
include a

lemma clear : grain b t ≫ w.gp = t.inc := by
  obtain ⟨j,e⟩ := w.gp_closed.exists_lift t.reduced t.inc (t.range.le.trans a.onGP)
  unfold grain
  erw [← e, Category.assoc j, w.gp_proj, Category.comp_id]

lemma close : ClosedImm (grain b t) :=
  (show ClosedImm (grain b t ≫ w.gp) by
    rw [a.clear]
    exact w.cube.red_closed t.closed).of_comp
    (ChartDimAPI.closed_immersion w.gp_closed).separated

lemma cart : Cup.Cart (grainMap b t) := by
  have c : Cup.Cart b.cool.map := crane b.cool
  exact (Cup.cart_red w.cube (c.airy a.fresh) t.closed t.stable).trans c

lemma charted : Charted t.space := let _ := a; w.cube.red t.closed.isLocallyClosed

lemma dim : DimLE t.space (width X) :=
  a.charted.dimLE_immersion w.sp (ChartDimAPI.closed_immersion a.close) w.dimSp

lemma pure : PQPProper (grain b t) :=
  .of_closedImm a.charted w.sp a.close

lemma selects : b.deck.Selects t :=
  ⟨a.whole,a.pure.comp a.proper⟩

lemma tiled (k : X.farm.special.gd.Tiled) :
    t.gd.Tiled :=
  k.closed (grainMap b t) a.cart a.close

lemma positive [GD.TileAPI R.k] (k : X.farm.special.gd.Tiled)
    {L} (h : L ∈ X.farm.special.gd.positive) :
    EPicR.pull t.map (EPicR.pull b.cool.map L) ∈ t.gd.positive := by
  erw [← EPicR.pull_comp]
  exact k.positive_closed ⟨w.sp,fun sq y => (a.fresh.base sq y).1.reduced⟩ (grainMap b t)
    a.cart a.charted a.close h

lemma at_top {p} (m : p ∈ t.set) (hp : HasDim p (width X)) :
    ptMap (snowProj X) p ∈ w.air := by
  obtain ⟨q,rfl⟩ := a.onGP m
  erw [← ptMap_comp,w.gp_proj,ptMap_id]
  exact w.in_air (dim_min ((w.sp.hasDim_immersion w.cube
    (ChartDimAPI.closed_immersion w.gp_closed) q).mp hp) w.dimSp)

end Crystal

lemma shard_range (s) : Set.range (ptMap (grain b (shard b w s))) = s.set := by
  erw [grain,ptMap_comp',Set.range_comp,(shard b w s).range]
  change _ '' (_ '' _) = _
  erw [← Set.image_comp,← ptMap_comp',w.gp_proj,show ptMap (𝟙 X.farm.special.space) = _root_.id from funext ptMap_id,
    Set.image_id]

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
