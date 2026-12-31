module

public import OAI.NumberTheory.Langlands.AG.GD.Pixel.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand
import OAI.NumberTheory.Langlands.AG.Spread
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Geometry of a harvested piece -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}

/-- One effective point. -/
structure Cell (p : Y.gd.Pixel) : Prop where
  ambient : Charted Y.space
  irred : IrreducibleSpace p.space.Pt
  dim : DimLE p.space (S.overhead O.level)

variable [ChartDimAPI R.k] [S.BedAPI] [NeZero O.level]

lemma ribbon (hy : Charted Y.space) {p : Y.gd.Pixel}
    (hd : DimLE p.space (S.overhead O.level)) : Nonempty p.Ribbon := by
  obtain ⟨n,t,e,ht,disj⟩ := (Y.bed hy).split p.closed p.stable hd
  exact ⟨{
    I := Fin n
    piece i := ⟨t i, (ht i).closed, (ht i).stable⟩
    le i := GD.Pixel.le_iff.mpr (by rw [e]; exact Set.subset_iUnion t i)
    cover := by
      rw [e]
      intro x hx
      obtain ⟨i,m⟩ := Set.mem_iUnion.mp hx
      exact ⟨i,m,fun j m' => by_contra fun ne => Set.disjoint_left.mp (disj ne) m' m⟩
    irred i := (ht i).irred
  }⟩

lemma special_airy (hy : Charted Y.space) : Y.gd.Airy := (Y.bed hy).fresh.toAiry

lemma special_stage (hy : Charted Y.space) {p : Y.gd.Pixel}
    (hp : PQPProper (p.inc ≫ Y.map)) :
    Cup.Stage O.spAct.gd p.gd (p.inc ≫ Y.map) :=
  ⟨p.space_charted hy,hp,_, (p.cart_map hy (special_airy hy)).trans Y.equivariant.actor_cart⟩

namespace Cell
variable {p : Y.gd.Pixel}

omit [S.BedAPI] [NeZero O.level] in
lemma piece (hy : Charted Y.space) (hd : DimLE p.space (S.overhead O.level))
    (r : p.Ribbon) (i) : Cell (r.piece i) := by
  refine ⟨hy, ?_, ((r.piece i).space_charted hy).dimLE_etale (p.space_charted hy)
    (r.open_base hy i).etale hd⟩
  exact spread_irred ((r.piece i).closed_inc hy).pt.isInducing (by
    rw [(r.piece i).range]; exact r.irred i)

omit [S.BedAPI] [NeZero O.level] in
lemma charted (h : Cell p) : Charted p.space := p.space_charted h.ambient

lemma cart (h : Cell p) : Cup.Cart p.map := p.cart_map h.ambient (special_airy h.ambient)

lemma root [WeightAtlasAPI R] [S.OrbitLaw] (h : Cell p) :
    ∃ x : RootPt Y R.home, point x.pt ⊥ ∈ p.set := by
  let f := p.inc ≫ Y.base
  have := h.irred
  obtain ⟨x,-⟩ := h.charted.exists_ratPt isOpen_univ.isLocallyClosed Set.univ_nonempty
  have st : S.Stand f :=
    ⟨h.charted,h.dim,_,_,h.cart.trans Y.equivariant_base.actor_cart⟩
  have t := st.closure_thin
  obtain ⟨y,e⟩ := t.charted.exists_ratPt_lift (S.bed _).charted (y := f.app x)
    (f := ((S.atlas _).red _).ι)
    (by rw [range_red]; exact subset_closure ⟨_,ptMap_ratPt f x⟩)
  obtain ⟨i,hi⟩ := WeightAtlasAPI.inspect (f.app x)
  obtain ⟨b,hb⟩ := Shape.OrbitLaw.through t.charted t.dim t.closed t.stable y _ (hi.trans e.symm)
  have low : b.low O.level = f.app x := by rw [Badge.low,hb,hi]
  exact ⟨⟨b,p.inc.app x,low⟩,p.mem (point x ⊥)⟩

omit [S.BedAPI] [NeZero O.level] in
lemma root_lift (h : Cell p) (x : RootPt Y R.home) (hx : point x.pt ⊥ ∈ p.set) :
    ∃ u, p.inc.app u = x.pt :=
  h.charted.exists_ratPt_lift h.ambient (by rw [p.range]; exact hx)

lemma dest [S.CrossingLaw] (h : Cell p) (x y : RootPt Y R.home)
    (hx : point x.pt ⊥ ∈ p.set) (hy : point y.pt ⊥ ∈ p.set) :
    (x.dest y).Nonempty := by
  obtain ⟨u,eu⟩ := h.root_lift x hx
  obtain ⟨v,ev⟩ := h.root_lift y hy
  have ex : x.badge.low O.level = (p.inc ≫ Y.base).app u := by rw [comp_app,eu,x.low]
  have ey : y.badge.low O.level = (p.inc ≫ Y.base).app v := by rw [comp_app,ev,y.low]
  obtain ⟨a,ha,b,hs,ht,hb,eq⟩ := S.crossing_cart (h.cart.trans Y.equivariant_base.actor_cart)
    h.charted h.dim h.irred v u y.badge.data x.badge.data ey ex
  obtain ⟨j,hj⟩ := Badge.starry (b := x.badge) (c := y.badge.act a ha) eq.symm
  refine ⟨j,a,ha,RootPt.ext hj ?_⟩
  have ed := (show p.gd.Edge b v u from ⟨hs,ht⟩).push p.map
  exact (ed.tgt.trans eu).symm.trans
    (Y.act.act_congr ((Shape.Actor.lower_refl _).symm.trans hb) (ed.src.trans ev))

end Cell
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
