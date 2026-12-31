module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility
import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
Every badge in stable expected dimension.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Filter
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [S.River]

variable [S.Store] [S.PortLaw] [S.CruiseLaw]

def Holds (l : ℕ) (y : (S.atlas l) (baseAlg R.k)) : Prop :=
  ∃ (X : Space R.k) (f : X ⟶ S.atlas l), Charted X ∧ DimLE X (S.overhead l) ∧ ClosedImm f ∧
    (S.gd l).Stable (Set.range (ptMap f)) ∧ (∃ x, f.app x = y)

lemma holds_stamp {a t m l : ℕ} {x : pt R.k ⟶ S.poles} (r : S.PortRange a t m)
    (hx : S.WithinCores x a) (h : S.Fits m l) (d : (S.lease t h x) (baseAlg R.k)) :
    S.Holds l d.val.2 := by
  let u := pb.snd (S.shore t m x) (S.run h)
  obtain ⟨c,e⟩ := S.cruise_lease r hx h
  have z := (S.shore_finite r hx).base (pb.isPullback _ (S.run h))
  have v := z.universallyClosed.isClosedMap.isClosed_range
  have s := (S.deliver h (show S.Safe t m x from ⟨_,r,hx⟩)).cart.range
  have ca := (S.atlas_pqp l).charted
  have cz := ca.red v.isLocallyClosed
  let j := ((S.atlas l).red (Set.range (ptMap u))).ι
  have m : ClosedImm j := ca.red_closed v
  obtain ⟨g,w⟩ := c.charted.reduced.exists_red_lift u (Set.Subset.refl _)
  have rj : Set.range (ptMap j) = Set.range (ptMap u) := range_red _
  refine ⟨_, j, cz, c.charted.dimLE_dense cz (f:=g) ?_ e, m, (by rw [rj]; exact s),
    g.app d, show (g ≫ j).app d = _ from congrArg (fun i => i.app d) w⟩
  apply Function.Surjective.denseRange
  intro y
  obtain ⟨x,hx⟩ : ptMap j y ∈ Set.range (ptMap u) := rj.subset ⟨y,rfl⟩
  refine ⟨x,ChartDimAPI.injective_pt (ChartDimAPI.closed_immersion m) ?_⟩
  rw [← ptMap_comp,show g ≫ j = u from w,hx]

variable [ClosedMarkerAPI R.p R.k R.n R.E]
  [BasicMarkAPI R.p R.k R.n R.E]

set_option backward.isDefEq.respectTransparency.types false in
lemma holds_high :
    ∀ᶠ l in atTop, ∀ b : Badge S (baseAlg R.k), S.Holds l (b.low l) := by
  obtain ⟨a,ha⟩ := S.visibility
  obtain ⟨q,hq⟩ := (Eon.high_valid S a).exists
  filter_upwards [eventually_ge_atTop q.l] with l hl b
  have h : S.Fits q.m l := ⟨hq.fits.pos,hq.fits.spare.trans (by exact_mod_cast hl)⟩
  obtain ⟨c,e,hp⟩ := S.visible_replace ha (VClosed.field _) b
  let f := (ptIso _).hom ≫ ofPoint hp.lift
  let x := f ≫ S.coreIncl a
  have hx : S.WithinCores x a := fun _ y => S.withinCores_incl a (f.app y)
  have w : c.pole = x.app () := by simp [x,f,hp.coreIncl_lift]
  have := S.holds_stamp hq.safe hx h (c.stamper _ h () w)
  change S.Holds l ((S.forget le_top).app c.data) at this
  rwa [e] at this

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
