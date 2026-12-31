module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UnaryAperture
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reindex
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Uniform margin via lift to the joint model

The special-fibre cone calculation is the same as for a single
model; we just don't assume the layer's dimension etc. Now given a
map of layers (embedding one slice into the family), a nice slice
model with a yielding divisor representing the restricted height
maps into the joint model by its universal property. The slice
class equals the pullback, checked on rows. Thus every slice inherits
the same margin.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace RibbonFamily

open Crewed

lemma slice_away (T : Trait S) (f : P.Map O) (e : f.e = 1) :
    (P.param T).Away (O.param T) f.map :=
  f.away_job e

variable {h : VHeight (O.param T)} {Y : Model O T} {M : Model P T}
  {D : VDivR Y.farm.param} {d : VDivR M.farm.param}

/-- Same calculation as `Model.Yielding.aperture`. -/
lemma Sheet.perturb [ChartedAPI R.k] [LandAPI S] [GD.TileAPI R.k]
    (s : Sheet O) (g : O.Gilded) (y : Y.Yielding D)
    (cy : Charted Y.farm.special.space)
    {w} (hw : S.ValidWidth w) :
    ∃ r : ℝ, 0 < r ∧
      Y.farm.hrz w - r • Y.farm.cl D ∈ Y.farm.special.gd.weak := by
  have c := s.special
  have b : O.land.gd.TileBase := GD.tileBase c ((LandAPI.fresh O.spAct).arr c).1
  obtain ⟨n,hn,L,e,a⟩ := y
  let L' := L.line.pull Y.farm.gdSp
  let f := Y.farm.special.landfall
  have cart := f.cart_of_level rfl
  have t := GD.TileAmple.of_relAmple (a.base Y.sp_cart) c cy O.land.gd
  have h := g.tiled.perturb b _ cart cy L' t (g.price hw)
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop 0).and h).exists
  have eq : Y.farm.cl (n • -D) = EPicR.cls L' := by
    rw [e,Farm.cl,LinearMap.comp_apply,VDivR.cls_of]
    exact EPicR.pull_cls ..
  rw [← eq,map_nsmul,map_neg,smul_neg,f.pull_hrz g.pos'] at h
  refine ⟨r⁻¹ * n,by positivity,GD.positive_weak ?_⟩
  have := Y.farm.special.gd.positive.smul_mem (inv_pos.mpr hr) h
  rw [smul_add,smul_neg,inv_smul_smul₀ hr.ne'] at this
  rw [mul_smul,Nat.cast_smul_eq_nsmul,sub_eq_add_neg,add_comm]
  exact this

variable [LandAPI S] [ChartedAPI R.k] [HeightModelAPI R.k]

lemma Sheet.lift (s : Sheet O) (y : h.IsModel Y.map)
    (cm : M.farm.job.Clean) (f : P.Map O) (e : f.e = 1)
    (cm' : M.Captures (VHeight.pull (slice_away T f e) h) d)
    (r : RealCoeff.Rational d) :
    ∃ a : M.farm.Map Y.farm, a.map ≫ Y.map = M.map ≫ f.map := by
  have b : M.farm.param.Away (O.param T) (M.map ≫ f.map) :=
    M.jobLift.away.comp (f.away_job e)
  have t : VHeight.Represented (VHeight.pull b h) :=
    (show VHeight.ofDivR _ d = VHeight.pull b h from cm') ▸ VHeight.represented_ofDivR r
  obtain ⟨g,u⟩ := (y.lift s.clean.charted cm.charted cm.normal cm.dense b t).exists
  have eqv : M.act.Equivariant Y.act g :=
    (Model.theater cm).eqvt (Z := Y) (Y := O.job) (noble_of_model (Y := Y.jobLift) y)
      (M.equivariant.trans (f.reindex_equivariant e T)) b u
  exact ⟨(Model.toMap f g u eqv).farmMap eqv,u⟩

variable [ClimateAPI S]

set_option backward.isDefEq.respectTransparency.types false in
lemma Sheet.transfer (s : Sheet O) (p : (1 : ℕ∞) ≤ O.level)
    (y : h.IsModel Y.map) (c : Y.Captures h D) {w} {r : ℝ}
    (margin : Y.farm.hrz w - r • Y.farm.cl D ∈ Y.farm.special.gd.weak)
    (m : M.Nice) (f : P.Map O) (e : f.e = 1)
    (cm : M.Captures (VHeight.pull (slice_away T f e) h) d)
    (ym : M.Yielding d) :
    M.farm.hrz w - r • M.farm.cl d ∈ M.farm.special.gd.weak := by
  have clm : M.farm.job.Clean := by
    refine ⟨m.charted,m.normal,?_⟩
    change Dense M.jobLift.job.nz
    rw [← M.generic_job]; exact m.dense
  have x := Model.climate clm m.layer
  have z := s.climate (noble_of_model (Y := Y.jobLift) y).toClean
  obtain ⟨a,u⟩ := s.lift y clm f e cm ym.rational
  have hgt : VHeight.ofDivR _ d = VHeight.ofDivR _ (a.transplant.fee D) := by
    change _ = VHeight.ofDivR _ (VDivR.pull _ a.away D)
    unfold Model.Captures at c cm
    rw [VHeight.ofDivR_pull,c,cm,← VHeight.pull_comp,← VHeight.pull_comp]
    congr 2
    exact u.symm
  have eq : d = a.transplant.fee D := by
    obtain ⟨rw⟩ := x.rows
    exact rw.ext x.good fun i => congrFun (congrFun hgt (rw.row i).A) ⟨_,(rw.row i).hx⟩
  have cls : M.farm.cl d = EPicR.pull a.special.gdMap (Y.farm.cl D) := by
    rw [eq]
    exact (a.ok x.good.toRegular z.good.toRegular).cl D
  rw [← a.pull_hrz p,cls,← map_smul,← map_sub]
  exact GD.weak_pull _ margin

lemma Sheet.margin [GD.TileAPI R.k] [LiftAPI R.toGround]
    (s : Sheet O) (g : O.Gilded) (v : h.Verdant) (c : Constant h)
    {w} (hw : S.ValidWidth w) :
    ∃ r : ℝ, 0 < r ∧ ∀ {P : Layer S} (f : P.Map O) (e : f.e = 1)
      {M : Model P T} {d}, M.Nice →
      M.Captures (VHeight.pull (slice_away T f e) h) d →
      M.Yielding d →
      M.farm.hrz w - r • M.farm.cl d ∈ M.farm.special.gd.weak := by
  obtain ⟨Y,y⟩ := joint_model s v c
  have z := s.climate (noble_of_model (Y := Y.jobLift) y).toClean
  obtain ⟨D,cD,yD⟩ := captured_of_model y z
  obtain ⟨r,hr,u⟩ := s.perturb g yD z.sp hw
  exact ⟨r,hr,fun f e _ _ m => s.transfer g.pos' y cD u m f e⟩

end RibbonFamily
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
