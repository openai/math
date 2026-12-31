module

public import OAI.NumberTheory.Langlands.HarborAssemble
public import OAI.NumberTheory.Langlands.AG.WP.Action
public import OAI.NumberTheory.Langlands.AG.GD.LiftAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborKite
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.GD.TileGeometry
public import OAI.NumberTheory.Langlands.AG.RelativeProp
public import OAI.NumberTheory.Langlands.AG.Pic.Relative
import OAI.NumberTheory.Langlands.AG.WP.Representatives
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# Raw peak: glider validity, coordinates and geometry
-/

@[expose] public section

noncomputable section

/-!
## Raw peak action across the perfect model
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands


open _root_.CategoryTheory Langlands.AG Space GD Shape

variable {R : Roster} {S : Shape R}

lemma Silo.perfect_sp {O : Layer S} {C : Air S O.level} (M : Silo O C)
    [IsPerfect R.p M.space] : IsPerfect R.p M.sp := by
  let V : Space R.k :=
    ⟨fun A => A, fun φ => φ, fun _ => rfl, fun _ _ _ => rfl⟩
  have : IsPerfect R.p R.toGround.line :=
    inferInstanceAs (IsPerfect R.p (V.onCore R.p))
  let z : pt R.k ⟶ R.line :=
    ⟨fun _ => (0 : R.Coord _), fun φ _ => (map_zero (core.map R.p φ).hom).symm⟩
  have sq : IsPullback M.spIncl (toPt _) M.t z :=
    isPullback_of_app (hom_ext fun _ x => x.2)
      (fun _ _ _ h _ => Subtype.ext h) (fun _ x _ h => ⟨⟨x, h⟩, rfl, rfl⟩)
  have : IsPerfect R.p (pt R.k) := ⟨fun _ => Function.bijective_id⟩
  exact sq.isPerfect _

lemma Special.perfect_arr {O : Layer S} (X : Special O)
    [IsPerfect R.p X.space] : IsPerfect R.p X.gd.arr := by
  have : IsPerfect R.p (S.atlas O.level) := PerfectLocal.isPerfect _
  have : IsPerfect R.p (S.gd O.level).arr := PerfectLocal.isPerfect _
  exact X.equivariant_base.actor_cart.isPerfect _

lemma Ordnance.PeakBody.perfect_arr [ChartedAPI R.k]
    {A : Ordnance S} {f : Fan S} (X : A.PeakBody f) :
    IsPerfect R.p X.G.arr := by
  have := X.sound.charted.isPerfect R.p
  have : IsPerfect R.p X.farm.special.space := X.P.sil.perfect_sp
  exact X.farm.special.perfect_arr


namespace Fan
variable (f : Fan S)

abbrev pocket := WP.space f.w (WP.family S.windrose)
abbrev pocketAct := WP.action f.w S.windrose
abbrev pocketπ := WP.π f.w (WP.family S.windrose)

def eye : f.pocket ⟶ f.wp :=
  WP.pullback f.w (toPt _) S.landForms

lemma pocket_pb : IsPullback f.pocketπ f.eye (toPt _) (toPt f.wp) :=
  (WP.isPullback f.w (toPt _) S.landForms).flip

/-- Insert the constant-fiber coordinate. -/
def showPocket : S.atlas 1 ×ₛ f.land ⟶ f.pocket :=
  WP.assemble (E := S.landForms) (w := f.w) (toPt _) prod.fst (prod.snd ≫ f.γ) rfl

lemma show_eye : f.showPocket ≫ f.eye = prod.snd ≫ f.γ := rfl

lemma show_pb : IsPullback f.showPocket prod.snd f.eye f.γ :=
  .of_right (prod.isPullback ..) f.show_eye f.pocket_pb

lemma show_pe : PerfectEquiv R.p f.showPocket :=
  (PerfectEquiv.proj R.p f.wp).base f.show_pb.flip


lemma show_ext {Y : Space R.k} [IsPerfect R.p Y] {a b : Y ⟶ S.atlas 1 ×ₛ f.land}
    (e : a ≫ f.showPocket = b ≫ f.showPocket) :
    a = b := by
  apply f.show_pb.hom_ext e
  apply perfection.hom_ext R.p
  change a ≫ f.showPocket ≫ f.eye = b ≫ f.showPocket ≫ f.eye
  rw [← Category.assoc, ← Category.assoc, e]

structure Glow where
  action : (S.gd 1).Action (prod.fst (Y := f.land))
  map : action.Equivariant f.pocketAct (refl _) f.showPocket

lemma exists_glow [ZariskiSep f.pocket] [Zariski f.land] [PerfectLocal R.p f.land] :
    Nonempty f.Glow :=
  (f.pocketAct.exists_lift_perfect f.show_pe rfl).elim fun q h => ⟨⟨q, h⟩⟩

abbrev Glow.glider {f : Fan S} (g : f.Glow) : f.Glider where
  rudder := g.action
  string := (WP.eLine f.w S.windrose).pull g.map.map

end Fan

lemma _root_.OAI.NumberTheory.Langlands.AG.EQC.incl_act {k : Type} [CommRing k] {Y : Space k} {G : GD Y}
    {I : Type} [Finite I] (E : I → EQC G) (N : EQC G)
    (q : (EQC.qsum E).val ⟶ N.val)
    {A} {x y : Y A} {a} (h : G.Edge a x y)
    (e : ∀ i z, q.app y ((EQC.incl E i).hom.app y ((E i).act h z)) =
        N.act h (q.app x ((EQC.incl E i).hom.app x z)))
    (v : (EQC.qsum E).val.obj x) :
    q.app y ((EQC.qsum E).act h v) = N.act h (q.app x v) := by
  classical
  let := Fintype.ofFinite I
  have hv : ∑ i, (EQC.incl E i).hom.app x (v i) = v := by
    change ∑ i, (QC.incl (fun i => (E i).val) i).app x (v i) = v
    simp_rw [QC.incl_app]
    exact Finset.univ_sum_single v
  change q.appL y _ = N.act h (q.appL x _)
  rw [← hv, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (EQC.incl E i).app_act]
  exact e i _


namespace Ordnance.PeakBody
variable {A : Ordnance S} {f : Fan S} (X : A.PeakBody f)

abbrev guide : X.farm.special.space ⟶ S.atlas 1 ×ₛ f.land :=
  prod.lift (X.farm.special.low X.level) (X.farm.spIncl ≫ X.P.dir)

abbrev aim : X.farm.special.space ⟶ f.pocket := X.guide ≫ f.showPocket

abbrev pen (w : f.w.Word) :=
  (EQC.pull X.one).obj
    (EQC.word (fun i => WP.eblock (S.windrose i)) w.val)

def sign (d : X.Dorsal) : (EQC.pull X.one).obj (WP.eforms f.w S.windrose) ⟶ X.L.sheaf where
  hom := (QC.pull X.aim).map (WP.q f.w (WP.family S.windrose))
  app_act h v :=
    EQC.incl_act X.pen X.L.sheaf _ h (fun w z => (d h w z).symm) v

lemma aim_ok (d : X.Dorsal) :
    ∃ h : f.pocketAct.Motion X.aim X.one,
      ((WP.eLine f.w S.windrose).pull h.map).cls = X.L.cls := by
  obtain ⟨j, _⟩ := WP.motion_iso (t := X.aim) (u := X.one) (X.sign d) (Iso.refl _) rfl
  exact ⟨_, ELine.cls_eq j⟩

end Ordnance.PeakBody

lemma _root_.OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant.motion_of_monic {k : Type} [CommRing k]
    {X Y Z W : Space k} {G : GD X} {H : GD Y} {p : Z ⟶ X} {q : W ⟶ X}
    {P : G.Action p} {Q : G.Action q} {f : Z ⟶ W} {v : Y ⟶ Z}
    {u : H.Map G (v ≫ p)} (e : P.Equivariant Q (refl G) f)
    (m : ∀ {a b : H.arr ⟶ Z}, a ≫ f = b ≫ f → a = b)
    {u' : H.Map G ((v ≫ f) ≫ q)} (hu : u.arr = u'.arr)
    (h : Q.Motion (v ≫ f) u') :
    P.Motion v u := by
  let z := pb.lift u.arr (H.src ≫ v) (show _ ≫ G.src = _ ≫ p from u.square_src)
  have eqn : z ≫ P.action = H.tgt ≫ v := by
    apply m
    ext A a
    refine (e.act _ _ (u.src a)).trans ?_
    exact (Q.act_congr (congrArg (·.app a) hu) rfl).trans (h.act ⟨rfl,rfl⟩)
  constructor
  rintro _ _ _ a ⟨rfl,rfl⟩
  exact congrArg (·.app a) eqn

lemma Fan.Glow.launch [ChartedAPI R.k]
    {A : Ordnance S} {f : Fan S} (g : f.Glow) (X : A.PeakBody f) (d : X.Dorsal) :
    ∃ V : X.G.Map g.action.gd X.guide,
      V.arr ≫ g.action.map.arr = X.one.arr ∧ linePull V g.glider.height = X.P.xi := by
  obtain ⟨m, e⟩ := X.aim_ok d
  have := X.perfect_arr
  have h : g.action.Motion X.guide X.one :=
    g.map.motion_of_monic f.show_ext rfl m
  refine ⟨h.map, rfl, ?_⟩
  rw [Fan.Glider.height, map_smul, X.xi_eq]
  exact congrArg (fun y => f.unitSlope • y) ((EPicR.pull_cls ..).trans
    (congrArg RealCoeff.of e))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
## WP edges for kite coordinates
-/

namespace OAI.NumberTheory.Langlands


open _root_.CategoryTheory AG Space

namespace AG.WP
-- Edge argument adapted from top of LatticeModifications/Wall/Garland;
-- here on a general WP itself.
variable {k : Type} [Field k] {X : Space k} {G : GD X}
variable {I : Type} [Finite I] (w : Weights I) (E : I → EQC G)
variable {K : Type} [Field K] [Algebra k K]

private def φ : CommAlgCat.of k K ⟶ CommAlgCat.of k (AlgebraicClosure K) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom ..)

lemma edge_fiberPure (j) :
    Tangent.FiberPure (E := fun i => (EQC.pull (action w E).map).obj (E i))
      (l := (w.power j).val) (eEdge w E j) := by
  intro K _ _ x
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, φ, ?_⟩
  let Q := AlgebraicClosure K
  let y := (space w (family E)).map φ x
  have : IsLocalRing (CommAlgCat.of k Q) := inferInstanceAs (IsLocalRing Q)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (line ..) y
  obtain ⟨z,hz⟩ := lift_field e
  exact ⟨z.v, e.vec, fun t => (e.coeff_smul_vec _).symm.trans
    (congrArg (· • e.vec) (hz.edge j t))⟩

private lemma covers [IsAlgClosed K] (x : space w (family E) (CommAlgCat.of k K)) :
    point x ⊥ ∈ QC.surjLocus (eBoundary w E).hom ∨
      ∃ j, point x ⊥ ∈ QC.surjLocus (eEdge w E j).hom := by
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)

  obtain ⟨e⟩ := QC.Line.Frame.nonempty (line ..) x
  obtain ⟨z,hz⟩ := lift_field e
  have aux {M} (m : M ⟶ (line w (family E)).sheaf) (t)
      (ht : IsUnit (e.coeff (m.app x t))) : point x ⊥ ∈ QC.surjLocus m := by
    rw [QC.surjLocus_field]
    intro y
    obtain ⟨a, ha⟩ := (ht.dvd : _ ∣ e.coeff y)
    refine ⟨a • t, ?_⟩
    refine ((m.appL x).map_smul ..).trans ?_
    exact e.coeff_injective ((e.coeff_smul ..).trans ((mul_comm ..).trans ha.symm))
  rcases Vec.regular_iff.mp hz.regular with hu | ⟨j,a,ha⟩
  · left
    exact aux _ (1 : K) ((hz.boundary.symm ▸ hu.pow w.D) :
      IsUnit (e.coeff ((boundary ..).eval _)))
  · right
    refine ⟨j, aux _ (WordTensor.power j a (w.mult j)) ?_⟩
    exact ((hz.edge_power j a).symm ▸ ha.pow (w.mult j) :
      IsUnit (e.coeff ((edge _ _ _).app _ _)))

lemma edge_surjLocus (x) :
    x ∈ QC.surjLocus (eBoundary w E).hom ∨
      ∃ j, x ∈ QC.surjLocus (eEdge w E j).hom := by
  induction x using Pt.inductionField with
  | point K x =>
    rw [show point x ⊥ = point ((space w (family E)).map φ x) ⊥ by
      rw [point_map]
      congr 1
      exact Subsingleton.elim ..]
    exact covers w E _


lemma pull_edges {Y : Space k} {H : GD Y} {v : Y ⟶ space w (family E)}
    (V : H.Map (action w E).gd v) :
    let L := ((eLine w E).pull V).sheaf
    let F i := (EQC.pull (V.trans (action w E).map)).obj (E i)
    ∃ (a : EQC.unit H ⟶ L)
      (c : ∀ i, EQC.word F (w.power i).val ⟶ L),
      (∀ i, Tangent.FiberPure (c i)) ∧
        ∀ x, x ∈ QC.surjLocus a.hom ∨ ∃ i, x ∈ QC.surjLocus (c i).hom := by
  refine ⟨(EQC.pull V).map (eBoundary w E), fun j => (EQC.pull V).map (eEdge w E j),
    fun j => Tangent.FiberPure.pull (E := fun i =>
      (EQC.pull (action w E).map).obj (E i)) (l := (w.power j).val) (s := eEdge w E j) (edge_fiberPure w E j) V,
      fun x => ?_⟩
  change x ∈ QC.surjLocus ((QC.pull v).map (eBoundary w E).hom) ∨
    ∃ j, x ∈ QC.surjLocus ((QC.pull v).map (eEdge w E j).hom)
  simp_rw [QC.surjLocus_pull]
  exact edge_surjLocus _ _ _

end AG.WP

namespace LatticeModifications.Wall.Fan.Glow
variable {R : Roster} {S : Shape R} {f : Fan S}

lemma kite [PerfectLocal R.p f.land] (g : f.Glow) : g.glider.Kite where
  coords {X G u} U := by
    let V := (g.action.equivariant_whisker U).map.trans g.map.map
    exact WP.pull_edges f.w S.windrose V
  perfect l h := ⟨inferInstance, (g.glider.sky _).cart.perfectLocal⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Glow

/-!
## Glider geometry and kite conclusion
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open _root_.CategoryTheory AG Space GD

variable {k : Type} [Field k]

lemma _root_.OAI.NumberTheory.Langlands.AG.RelAmple.pre_affine {X Y Z : Space k} {f : Y ⟶ X} {g : Z ⟶ Y}
    {L : QC.Line Y} (h : RelAmple f L) (a : Affine g) :
    RelAmple (g ≫ f) (L.pull g) :=
  Pic.isRelAmple_cls.mp ((Pic.isRelAmple_cls.mpr h).pull_affine a)

lemma _root_.OAI.NumberTheory.Langlands.AG.GD.Tiled.pair [TileAPI k] [ChartDimAPI k] [AmpleAPI]
    {X Y : Space k} {G : GD X}
    (t : G.Tiled) (b : G.TileBase)
    (P : G.Action (prod.fst (Y := Y))) (hy : Charted Y)
    (L : ELine P.gd) (ha : RelAmple prod.fst L.val) :
    P.gd.Tiled ∧ P.gd.TileBase :=
  ⟨t.transfer b P.map P.cart (b.obj.prod hy) L (tileAmple_rel ha b.obj (b.obj.prod hy) G),
    b.pull P.map P.cart (b.obj.prod hy)⟩

variable {R : Roster} {S : Shape R}
namespace Fan

lemma Glow.string_val {f : Fan S} (g : f.Glow) :
    g.glider.string.val = f.line.pull prod.snd := by
  let L := WP.line f.w S.landForms
  have e : WP.line f.w (WP.family S.windrose) = L.pull f.eye :=
    (WP.pullback_line f.w (S.atlas 1).toPt S.landForms).symm
  calc
    _ = (WP.line f.w (WP.family S.windrose)).pull f.showPocket := rfl
    _ = L.pull (f.showPocket ≫ f.eye) := by rw [e]; rfl
    _ = _ := by rw [f.show_eye]; rfl

lemma Glow.stringUp_val {f : Fan S} (g : f.Glow)
    {X : Space R.k} {G : GD X} {u} (U : G.Map (S.gd 1) u) :
    (g.glider.stringUp U).val = f.line.pull prod.snd := by
  change g.glider.string.val.pull (prod.map u (𝟙 _)) = _
  rw [g.string_val]; rfl

variable [WP.API] (f : Fan S)

private lemma geo : WP.Geometry f.w S.landForms :=
  WP.geometry _ (fun _ => (QC.free_hasRank ..).isBundle)

lemma land_ample : RelAmple (toPt f.land) f.line := by
  have : IsScheme f.wp := f.geo.scheme
  exact f.geo.relAmple.pre_affine (perfection.affine_proj _ _)

lemma pocket_scheme : IsScheme f.pocket := by
  have := (S.atlas_affine 1).scheme
  exact (WP.geometry f.w (E := WP.family S.windrose) (fun _ =>
    (QC.free_hasRank ..).isBundle)).scheme


variable [AmpleAPI]

lemma land_perfectQP : PerfectQP f.land := by
  have hp : ProjMap (toPt f.wp) := ⟨f.geo.proper_π, _, f.geo.relAmple⟩
  exact hp.qp.perfection R.p

variable [ChartDimAPI R.k]

lemma land_local : PerfectLocal R.p f.land := by
  have := f.land_perfectQP.qcSepScheme
  have := f.land_perfectQP.charted.isPerfect R.p
  infer_instance

lemma glow : Nonempty f.Glow := by
  have := f.pocket_scheme
  have := f.land_perfectQP.qcSepScheme
  have := f.land_local
  exact f.exists_glow

variable [TileAPI R.k]

lemma Glow.valid {f : Fan S} (g : f.Glow) : g.glider.Valid where
  tile U t b :=
    t.pair b (g.glider.sky U) f.land_perfectQP.charted (g.glider.stringUp U)
      (by rw [g.stringUp_val]; exact f.land_ample.base (prod.isPullback ..).flip)
  launch := g.launch

end Fan

lemma Shape.kiteAPI [WP.API] [AmpleAPI] [ChartDimAPI R.k] [TileAPI R.k] :
    S.KiteAPI where
  kite f :=
    have := f.land_local
    f.glow.elim fun g => ⟨_, g.valid, g.kite⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
