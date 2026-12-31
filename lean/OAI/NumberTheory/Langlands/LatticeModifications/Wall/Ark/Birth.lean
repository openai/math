module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ThirdAccess
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Tide
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Source
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Centered ark from a strict specialization larger than overhead. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space Set Shape

section

variable {k : Type} [Field k] [ChartDimAPI k]
  {X Z : Space k}

lemma rat_dim (hx : Charted X) (c : X (baseAlg k)) : dimCl (point c ⊥) = 0 := by
  have := hx.t0
  exact dimCl_eq_zero.mpr (isMax_iff_closed.mpr (hx.isClosed_ratPt _))

private lemma rise (hx : Charted X) {f : Z ⟶ X} (hf : PQPChart f)
    {s : Set X.Pt} (hs : IsClosed s) (z : Z (baseAlg k))
    {x : X.Pt} (xs : x ∈ s) (h : x ≤ point (f.app z) ⊥) (hd : 0 < dimCl x) :
    ∃ y, y ≤ point z ⊥ ∧ ptMap f y ∈ s ∧ 0 < dimCl y := by
  have hz := hf.domain.charted
  have := hz.t0
  have := hz.noetherian
  have := hz.quasiSober
  by_contra! n
  obtain ⟨u,hu,m,e⟩ := isolate_closed (hs.preimage (continuous_ptMap f)) (point z ⊥)
    (fun y hy h => isMax_iff_closed.mp
      (dimCl_eq_zero.mp (le_antisymm (n y h hy) bot_le)))
  have op := hf.etale.smooth.flat.isOpenMap hf.etale.smooth.locallyFinitePresentation
  obtain ⟨y,hy,rfl⟩ := Specializes.mem_open h (op u hu) ⟨_,m,ptMap_point ..⟩
  rw [e y hy xs,ptMap_point,rat_dim hx] at hd
  exact lt_irrefl _ hd

private lemma centered [IsAlgClosed k] (hx : Charted X) (c : X (baseAlg k))
    (cover : ∃ Z, ∃ f : Z ⟶ X, PQPChart f ∧ c ∈ range f.app)
    {s : Set X.Pt} (hs : IsClosed s)
    {x : X.Pt} (xs : x ∈ s) (h : x ≤ point c ⊥) (hd : 0 < dimCl x) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K),
      Algebra.trdeg k K = 1 ∧
      ∃ (V : CFF.Place k K) (r : Bay V ⟶ baseAlg k) (p : X (Bay V)),
        IsLocalHom r.hom ∧ X.map r p = c ∧
        point (X.map (sea V) p) ⊥ ∈ s ∧ dimCl (point (X.map (sea V) p) ⊥) = 1 := by
  obtain ⟨Z,f,hf,z,rfl⟩ := cover
  obtain ⟨y,yz,m,pos⟩ := rise hx hf hs z xs h hd
  have hz := hf.domain.charted
  obtain ⟨K,_,_,_,d,V,t,e,u,v⟩ :=
    stream hf.domain.locallyFiniteExpansion yz pos (rat_dim hz z)
  obtain ⟨r,hr⟩ := reduction V d
  let j : Bay V ⟶ baseAlg k := CommAlgCat.ofHom r
  refine ⟨K,_,_,inferInstance,d,V,j,f.app t,hr,?_,?_⟩
  · have : IsLocalHom j.hom.toRingHom := ⟨fun a h => hr.1 a h⟩
    have foot : primeMap j ⊥ = IsLocalRing.closedPoint _ :=
      (congrArg _ (Subsingleton.elim ..)).trans (IsLocalRing.comap_closedPoint j.hom.toRingHom)
    rw [← f.naturality]
    apply congrArg f.app
    exact hz.ratPt_injective (by unfold ratPt; rw [point_map,foot,e])
  · rw [← f.naturality,← ptMap_point,hz.dimCl_etale hx hf.etale]
    exact ⟨Specializes.mem_closed (ptMap_mono f u) hs m,v⟩

omit [ChartDimAPI k] in
private lemma wake {K : Type} [Field K] [Algebra k K]
    (V : CFF.Place k K) (p : X (Bay V)) (q : PrimeSpectrum (Bay V)) :
    point (X.map (sea V) p) ⊥ ≤ point p q := by
  rw [point_map]
  have b : primeMap (sea V) ⊥ = ⊥ := by
    ext x
    change (x.1 = (0 : V.ring).1) ↔ x = 0
    exact Subtype.ext_iff.symm
  exact Specializes.map ((PrimeSpectrum.le_iff_specializes _ _).mp (b.trans_le bot_le))
    (continuous_point _)

end

variable {R : Roster} [ChartDimAPI R.k] {S : Shape R} {O : Layer S}
  [NeZero O.level] {Y : Special O}
  {A : R.Alg}
  {H : Hold Y} (t : Tide H)
  (z : RootPt Y (baseAlg R.k))

include t
namespace Tide

private lemma castOff (C : S.FullMat (baseAlg R.k))
    (ec : Y.base.app z.pt = Shape.jet O.level C)
    {v : Y.space.Pt} (hv : v ∈ H.s.set) (vz : v ≤ point z.pt ⊥)
    (dv : (Fintype.card (S.Wing O.level) : ℕ∞) < dimCl v) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra R.k K) (_ : IsAlgClosed K) (_ : CharP K R.p),
      Algebra.trdeg R.k K = 1 ∧
      ∃ (V : CFF.Place R.k K) (r : Bay V ⟶ baseAlg R.k) (p : Y.space (Bay V)),
        IsLocalHom r.hom ∧ Y.space.map r p = z.pt ∧
        (∀ q, point p q ∈ H.s.set) ∧
        dimCl (point (Y.space.map (sea V) p) ⊥) = 1 ∧
        (wing (Shape.jet O.level C)).app (Y.base.app p) = fun _ => 0 := by
  let f := Y.base ≫ wing (Shape.jet O.level C)
  let g := toPt Y.space ≫ R.meadowZero (S.Wing O.level)
  have eq : f.app z.pt = g.app z.pt := by
    rw [Space.comp_app,ec,baseWing]; rfl
  obtain ⟨u,m,vu,uz,du⟩ := t.prism H.stage f g vz ((panel_zero (K := R.k) ..).mpr eq)
  have pos : 0 < dimCl u := by
    rw [← ENat.add_lt_add_iff_right (ENat.natCast_ne_top (Fintype.card (S.Wing O.level))),zero_add]
    exact dv.trans_le du
  obtain ⟨K,_,_,_,d,V,r,p,lr,e,⟨pm,pa⟩,pd⟩ :=
    centered H.stage z.pt (t.cover (.field R.k) _)
      (H.s.closed.inter ((panel f g).isClosed_zeroSet (QC.free_hasRank ..).isBundle))
      ⟨Specializes.mem_closed vu H.s.closed hv,m⟩ uz pos
  have := charP_of_injective_algebraMap (algebraMap R.k K).injective R.p
  refine ⟨K,_,_,inferInstance,inferInstance,d,V,r,p,lr,e,
    fun q => Specializes.mem_closed (wake V p q) H.s.closed pm,pd,?_⟩
  change f.app p = g.app p
  apply meadow_inj (sea V) Subtype.val_injective
  rw [← f.naturality,← g.naturality]
  exact (panel_zero (K := K) ..).mp pa

variable [MeadowQP R.toGround] [RoomLaw R] [WingIsolation R] [OrbitLaw S]

lemma born (hz : Selected H z)
    {v : Y.space.Pt} (hv : v ∈ H.s.set) (vz : v ≤ point z.pt ⊥)
    (dv : (Fintype.card (S.Wing O.level) : ℕ∞) < dimCl v)
    {x : RootPt Y A} (hx : Rel x (z.map (fromBase A))) :
    ArkExists H x := by
  obtain ⟨C,hC⟩ := represent ⊤ (by simp) z.badge.data
  have ec : Y.base.app z.pt = Shape.jet O.level C := by
    rw [← z.low,Badge.low,← hC,← baseClimb (l := O.level) C]
    exact lowClimb C _ (baseWing C)
  obtain ⟨K,_,_,_,_,d,V,r,p,lr,e,pm,pd,w⟩ := t.castOff z C ec hv vz dv
  obtain ⟨y,hy,yz,yp,yd⟩ := t.cargo (vc V) r lr hz p pm _ (lowClimb C _ w) e (by
    rw [← (climb C O.level).naturality,← Y.base.naturality,e,ec,baseClimb,hC])
  refine ⟨K,_,_,_,_,V,y.map (sea V),d,hy.map _,?_,?_⟩
  · have afloat : Afloat C (y.map (sea V)).badge := by
      refine Afloat.of_climb (Y.base.app (Y.space.map (sea V) p)) ?_ ?_
      · rw [← ptMap_point,← ec,← ptMap_point,← e,point_map r]
        exact ptMap_mono Y.base (wake V p _)
      · change (S.atlas ⊤).map (sea V) y.badge.data = _
        rw [yd,← (climb C O.level).naturality,← Y.base.naturality]
    rintro ⟨z₀,h₀⟩
    obtain ⟨z',ez⟩ := afloat.rigid t.dye _ h₀
    rw [← yp] at pd
    change dimCl (point (y.map _).pt ⊥) = 1 at pd
    rw [ez,RootPt.map,point_map,Subsingleton.elim (primeMap _ ⊥) ⊥,rat_dim H.stage] at pd
    exact zero_ne_one pd
  · intro y' hy' h
    have rel := hy.reflect hy' (f := sea V) Subtype.val_injective h
    refine ⟨r ≫ fromBase A,hx.trans ?_⟩
    rw [← yz,← RootPt.map_comp]
    exact rel.map _

omit [RoomLaw R] [WingIsolation R] in
lemma along [PerfectRing A R.p] [IsDomain A] (v : VClosed A)
    {x : RootPt Y A} (hx : Selected H x) (high : S.Altitude O.level)
    (h : Sampling.Tracing x) : Moves x ∧ ArkExists H x := by
  have := v.valuation
  have := v.algClosed
  let F := CommAlgCat.of R.k (FractionRing A)
  have := charP_of_injective_algebraMap (algebraMap R.k (FractionRing A)).injective R.p
  let φ : A ⟶ F := toFrac A
  have bot : primeMap φ ⊥ = ⊥ := by
    ext a
    exact (map_eq_zero_iff φ.hom (IsFractionRing.injective ..))
  let y := x.map φ
  obtain ⟨σ,e⟩ := h.pad
  have pd : dimCl (point y.pt ⊥) = 1 := by
    unfold y
    rw [RootPt.map,point_map,bot,h.curve]
  have eq : point (y.badge.low O.level) ⊥ = point (x.badge.low O.level) ⊥ := by
    unfold y
    rw [RootPt.map,Badge.low_map,point_map,bot]
  have pad : σ.app (y.badge.low O.level) = y.badge.data := by
    unfold y
    rw [RootPt.map,Badge.low_map,σ.naturality,e]
    rfl
  have m : Moves y := by
    rintro ⟨z,hz⟩
    obtain ⟨W,f,c,d,cl,st,r,er⟩ := high.thin z.badge
    let q : Reef S O.level := ⟨W,f,cl,st,c,d⟩
    have on := q.rel hz.symm (by
      refine ⟨point r ⊥,?_⟩
      change ptMap f _ = _
      rw [ptMap_point,er,RootPt.map,Badge.low_map,point_map,
        Subsingleton.elim (primeMap _ ⊥) ⊥])
    obtain ⟨b,hb⟩ := q.aground t.dye on σ pad (by
      rw [eq]
      exact (h.thin W f c d cl st (by rw [← eq]; exact on)).le)
    obtain ⟨z',ez⟩ := hz.constant_badge b hb
    rw [ez,RootPt.map,point_map,Subsingleton.elim (primeMap _ ⊥) ⊥,rat_dim H.stage] at pd
    exact zero_ne_one pd
  exact ⟨m.descend, t.moving_ready v hx ⟨y,.refl _,m,pd.le,σ,pad⟩⟩

end Tide
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
