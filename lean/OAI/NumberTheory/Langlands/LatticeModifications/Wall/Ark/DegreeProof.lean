module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.DegreePositiveAPI.Degree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Reef
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Eddy
import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongWeak

/-! Degree positivity via trapping on thin stable pieces. -/
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open AG Space _root_.CategoryTheory Set Shape Sampling

section
variable {k : Type} [Field k] [IsAlgClosed k] [ChartedAPI k] [GD.TileAPI k]
  {X : Space k} {G : GD X} {D : CFF.FunctionField k}

lemma refuge (x : CFF.Song D G) (hb : G.TileBase) (ht : G.Tiled)
    {a : EPicR G} (ha : a ∈ G.positive) (hd : x.degreeR a ≤ 0)
    {U} (hs : G.Stable U) (ho : IsOpen U) (hx : point x.gen ⊥ ∈ U) :
    ∃ (W : Space k) (_ : IsQuasiAffine W) (f : W ⟶ X) (_ : Mono f)
      (H : GD W) (F : H.Map G f), F.Cart ∧
      (∀ w, x.loc w ∈ range f.app) ∧ range (ptMap f) ⊆ U := by
  obtain ⟨r,hr⟩ := ht
  have rd : x.degreeR r ≤ 0 := by
    obtain ⟨t,ht,h⟩ := ha (-r)
    have := x.degreeR_nonneg h
    rw [map_add,map_smul,map_neg,smul_eq_mul] at this
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hd]
  let s : G.Pixel := ⟨_,G.isClosed_hull _,G.stable_hull {point x.gen ⊥}⟩
  let y := x.pixel s (G.mem_hull_singleton _)
  have hp : s.gd.PrincipalPoint (point y.gen ⊥) := by
    obtain ⟨u,e,h⟩ := hb.hull_point (point x.gen ⊥)
    have eq : u = point y.gen ⊥ := by
      apply injective_ptMap (X.red _).ι
      rw [e,ptMap_point]
      rfl
    exact eq ▸ h
  have lc := s.closed.isLocallyClosed
  obtain ⟨V,hV,p,m⟩ := (hr.red hb s.stable s.closed).inside
    (hb.red s.stable lc) hp (hs.preimage s.map) (ho.preimage (continuous_ptMap _)) (by
      rw [mem_preimage,ptMap_point]; exact hx)
  refine ⟨_,p.quasi,_,?_,_,(s.gd.onSetMap V).trans s.map,
    p.stable.cart_onSet.trans (hb.cart_red s.stable lc),?_,?_⟩
  · exact mono_comp ..
  · intro w
    refine ⟨⟨y.loc w, ?_⟩,rfl⟩
    intro q
    by_contra hq
    obtain ⟨n,hn,_,en,L,e,t,hi,ev⟩ := p.shade
    have ee : EPicR.cls L = n • EPicR.pull s.map r := by
      rw [EPicR.cls,e]
      exact en.symm
    have pos := y.section_degree_pos L t hi (by rw [ev]; exact hV) w q (by rw [ev]; exact hq)
    rw [ee,map_nsmul,nsmul_eq_mul,y.degreeR_pull] at pos
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) rd).not_gt pos
  · rintro _ ⟨z,rfl⟩
    rw [ptMap_comp]
    exact m ((range_ptMap_onSet V).subset (mem_range_self _))

end
variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

variable {K : CFF.FunctionField R.k} {T : Finset K.Places}

lemma deflation (b : BG Y K T)
    [ChartedAPI R.k] [GD.TileAPI R.k]
    (hy : Y.gd.TileBase) (s : Y.gd.Pixel)
    (hb : point b.gen.pt ⊥ ∈ s.set) (ht : s.gd.Tiled)
    {a : EPicR s.gd} (ha : a ∈ s.gd.positive)
    (hd : (b.song.pixel s hb).degreeR a ≤ 0) :
    Eddy b := by
  have lc := s.closed.isLocallyClosed
  have cut {U} := refuge (b.song.pixel s hb) (hy.red s.stable lc) ht ha hd (U := U)
  constructor
  · intro w Z hc hs hw
    by_contra hz
    obtain ⟨_,_,f,_,_,_,_,lift,m⟩ := cut (hs.compl.preimage s.map)
      (hc.isOpen_compl.preimage (continuous_ptMap _)) (by
        rw [mem_preimage, ptMap_point]; exact hz)
    obtain ⟨u,e⟩ := lift w
    have h := m (mem_range_self (point u (primeMap (K.locRes w) ⊥)))
    rw [ptMap_point,e,mem_preimage,ptMap_point] at h
    apply h
    change point (b.sat w).pt _ ∈ Z
    rw [← point_map]; exact hw
  · obtain ⟨_,q,f,_,_,F,c,lift,_⟩ :=
      cut s.gd.stable_univ isOpen_univ (mem_univ _)
    refine ⟨_,q,_,?_,_,F.trans s.map,c.trans (hy.cart_red s.stable lc),?_⟩
    · exact mono_comp ..
    · intro w
      obtain ⟨u,e⟩ := lift w
      exact ⟨u,congrArg s.inc.app e⟩

variable [MeadowQP R.toGround]
  [Clearance R.toGround] [RoomLaw R] [WingIsolation R] [ChartDimAPI R.k]
  [AmpleAPI]
  {b : BG Y K T}

/-- If invariant sections cannot detect the BG, use a thin reef through
one center to trap it. -/
lemma Eddy.dead [OrbitLaw S] [NeZero O.level] (h : Eddy b) (prism : Prism R.toGround) (dye : Dye S)
    (high : S.Altitude O.level) (hm : Moving b) : False := by
  let w : K.Places := Classical.ofNonempty
  obtain ⟨W,f,c,d,cl,st,x,e⟩ := high.thin (b.center w).badge
  let q : Reef S O.level := ⟨W,f,cl,st,c,d⟩
  have inv := h.generic w ((cl.pt.isClosed_range).preimage
    (continuous_ptMap Y.base)) (st.preimage Y.equivariant_base.map)
  rw [mem_preimage,mem_preimage,ptMap_point,ptMap_point,← (b.center w).low,← b.gen.low] at inv
  have on : q.On b.gen.badge := inv ⟨point x ⊥,by rw [ptMap_point,e]⟩
  let F := AlgebraicClosure K.Generic
  let i : K.Gen ⟶ CommAlgCat.of R.k F :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K.Generic F)
  have := charP_of_injective_algebraMap (algebraMap R.k F).injective R.p
  obtain ⟨y,r,C,hy⟩ := normalize prism (b.gen.map i)
  obtain ⟨badge,hb⟩ := hy.aground dye q (q.rel r (by
    rwa [Reef.On,RootPt.map,Badge.low_map,point_map,Subsingleton.elim (primeMap _ ⊥) ⊥]))
  apply hm
  exact h.constant b badge (str_desc i.hom.injective (by
    rw [← Badge.map_comp,fromBase_comp,hb]
    exact r.str_eq))

public theorem degree [CourtyardAPI R.k] [GD.TileAPI R.k]
    (orbit : ∀ S : Shape R, OrbitLaw S) (prism : Prism R.toGround)
    (dye : ∀ S : Shape R, Dye S) : DegreePositiveAPI R where
  pos {S O _ Y} _ hy high {_ _} b hm s hb ht _ ha := by
    have := orbit S
    have base : Y.gd.TileBase :=
      ⟨hy,fun sq hz => (Y.act.fresh.base sq hz).1.reduced⟩
    by_contra! hd
    exact (deflation b base s hb ht ha hd).dead prism (dye S) high hm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
