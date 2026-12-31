module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Funnel

/-!
# Affineness on the lawn
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

def lawn : Set X.farm.space.Pt :=
  airspace X ∩ (ptMap X.P.dir ⁻¹' Set.range (ptMap f.meadow))

abbrev grass := X.farm.space.onSet (lawn X)

structure Green : Prop where
  calm : Calm X
  lawnOpen : IsOpen (lawn X)
  iso : IsoAbove (proj X) (lawn X)
  maps : Set.MapsTo (ptMap (proj X)) (blue X) (lawn X)

variable {X}

lemma Calm.green (w : Calm X) (h : OpenImm f.meadow) : Green X := by
  have := h.mono
  refine ⟨w,(airspace_open X).inter (h.isOpen.preimage (continuous_ptMap _)), ?_, ?_⟩
  · intro A x hx
    have u := (generic_unit (temp X x)).mp fun p => (hx p).1
    obtain ⟨v,hv⟩ := h.exists_lift_point (X.P.dir.app x) (fun p => (hx p).2)
    refine ⟨⟨(x, tilt f (f.sprout (temp X x)) v), (w.mem x u _).mpr ?_⟩, rfl, ?_⟩
    · erw [sail,untwist, tilt_mul, Ring.inverse_mul_cancel _ (sprout_unit f u), tilt_one,hv]
    · rintro ⟨⟨z,v'⟩,e⟩ (rfl : z = x)
      have eq := app_injective _ (hv.trans ((w.mem z u v').mp e))
      refine Subtype.ext (Prod.ext rfl ?_)
      change v' = tilt _ _ v
      erw [eq,untwist, tilt_mul, Ring.mul_inverse_cancel _ (sprout_unit f u), tilt_one]
  · refine byPerfect fun y p uniq hp => ?_
    have unit := (blue_point (y:=y)).mp (fun q => (uniq q).symm ▸ hp)
    refine ⟨hp, ?_⟩
    change point (X.P.dir.app ((proj X).app y)) p ∈ Set.range (ptMap f.meadow)
    rw [(w.mem _ unit ((vec X).app y)).mp y.property]
    exact ⟨point _ _,rfl⟩

namespace Green
variable (g : Green X)

def pick : (grass X).space ⟶ Y X where
  app x := (g.iso x.val x.property).exists.choose
  naturality φ x := (g.iso _ ((grass X).space.map φ x).property).unique (g.iso _ ((grass X).space.map φ x).property).exists.choose_spec (by
    rw [(proj X).naturality, (g.iso _ x.property).exists.choose_spec]
    rfl)

lemma picked (y : Y X A) (x : (grass X).space A) (e : (proj X).app y = x.val) :
    g.pick.app x = y :=
  (g.iso _ x.property).unique (g.iso _ x.property).exists.choose_spec e

def plus (r : S.Rung) : (grass X).space ⟶ R.line where
  app x := (1 + (vec X).app (g.pick.app x) r : R.Coord _)
  naturality φ x := by
    rw [g.pick.naturality, (vec X).naturality]
    change _ = (core.map R.p φ).hom (1 + _)
    rw [map_add,map_one]; rfl

def neat : Set X.farm.space.Pt :=
  ptMap (grass X).ι '' (⋂ r, ptMap (g.plus r) ⁻¹' R.generic)

lemma neat_open : IsOpen g.neat :=
  (openImm_onSet g.lawnOpen).isOpenMap _ (isOpen_iInter_of_finite fun _ =>
    generic_open.preimage (continuous_ptMap _))

lemma lawn_neat : g.neat ⊆ lawn X := by
  rintro _ ⟨y,-,rfl⟩
  cases y with | point A y p => exact y.property p

lemma plus_unit (x : (grass X).space A) (m : ∀ p, point x.val p ∈ g.neat) (r) :
    IsUnit (M:=R.Coord A) ((g.plus r).app x) := by
  refine (generic_unit _).mp fun p => ?_
  obtain ⟨y,hy,e⟩ := m p
  have eq := (openImm_onSet g.lawnOpen).injective
    (show ptMap (grass X).ι y = ptMap (grass X).ι (point x p) from e)
  exact Set.mem_iInter.mp (eq ▸ hy) r

def verge := (closure (airspace X \ g.neat))ᶜ

lemma verge_open : IsOpen g.verge := isClosed_closure.isOpen_compl

lemma air_verge : airspace X ∩ g.verge ⊆ g.neat :=
  fun _ h => by_contra fun n => h.2 (subset_closure ⟨h.1,n⟩)

open IsLocalRing

lemma verge_root [ChartDimAPI R.k] {p n}
    (d : DimLE X.farm.space (n+1)) (root : X.farm.param.RootPoint p)
    (top : HasDim p n) :
    p ∈ g.verge := by
  obtain ⟨a,y,eq,e,zero⟩ := g.calm.dip root
  let z := (Y X).map a.A.ι y
  have ez : (proj X).app z = X.farm.space.map a.A.ι a.x := by
    erw [(proj X).naturality,e]; rfl
  have haz := (airspace_pt _).mpr (ez.symm ▸ Parameter.unit a.A rfl a.hx :
    IsUnit (X.farm.param.val ((proj X).app z)))
  let x : (grass X).space a.A.K := ⟨(proj X).app z, fun q => g.maps (show point z q ∈ _ from haz q)⟩
  refine funnel X.sound.charted X.sound.normal top d (airspace_open X) g.neat_open ?_
    ⟨haz ⊥,point x ⊥,Set.mem_iInter.mpr (fun r => ?_),rfl⟩ ?_
  · erw [airspace_eq]; exact fun hp => hp root.1
  · change point (X:=R.line) (1 + (vec X).app (g.pick.app x) r : R.Coord _) _ ∈ R.generic
    erw [generic_point,map_add,map_one,g.picked z x rfl]
    erw [(vec X).naturality]
    erw [proj_map (x := (vec X).app y r), ← a.A.ι.hom.map_one,← a.A.ι.hom.map_add]
    intro h
    exact (zero r) ((eq_neg_of_add_eq_zero_right (a.A.ι_eq_zero.mp h)).symm ▸ isUnit_one.neg)
  · erw [ez,point_map,← eq]
    exact (specializes_closedPoint _).map (continuous_point a.x)

end Green
end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
