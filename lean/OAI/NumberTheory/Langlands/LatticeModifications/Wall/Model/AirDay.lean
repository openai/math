module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UnaryAperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker

/-!
# High-level geometry of nice models over gilded layers
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed

namespace Model.Nice

variable {X : Model O T} (x : X.Nice)
variable [AirAPI S] [LandAPI S] [DeltaAPI R.toGround]
include x

lemma pure : PureDim X.space (O.raw + 1) :=
  x.noble.pure_dim x.layer.clean x.layer.habit.pure

variable [ClimateAPI S] [ChartedAPI R.k] [GD.TileAPI R.k] (g : O.Gilded)
include g

lemma day [CrownAPI S] : X.farm.Day S.dim := by
  obtain ⟨_,y⟩ := x.toPolarized.yielding
  refine x.climate.day (LandAPI.fresh X.special.act).toAiry
    (LandAPI.flat X.special.act) (y.gilded x.toValid g).1
    (CrownAPI.short _ g.pos x.climate.sp ?_)
  rw [O.overhead_eq]
  exact x.climate.dim_sp x.pure

omit [DeltaAPI R.toGround] in
lemma access : ∃ d, VDivR.Eff d ∧
    ∀ ⦃w⦄, S.ValidWidth w → ∃ ε : ℝ, 0 < ε ∧
      X.farm.hrz w - ε • X.farm.cl d ∈ X.farm.special.gd.positive := by
  obtain ⟨_,y⟩ := x.toPolarized.yielding
  obtain ⟨r⟩ := x.climate.rows
  obtain ⟨_,e⟩ := r.bounded y.rational.neg
  refine ⟨_,e,fun w hw => ?_⟩
  rw [map_sub,map_nsmul,X.farm.cl_scalar,map_neg,nsmul_zero,zero_sub,neg_neg]
  exact y.aperture x.toValid g hw

variable {Y : Model P T} (y : Y.Nice)
  (f : X.Map Y) (a : X.act.Equivariant Y.act f.map)
  (e : f.layer.e = 1)
include y e

omit [DeltaAPI R.toGround] in
lemma permit_transfer [PermitAPI S] [HeightTransportAPI R.k]
    (pg : P.Gilded)
    (h : ∀ A : ValEnv R.k, IsAlgClosed A.K → Function.Surjective (f.layer.map.app (A := A.R)))
    (r) : (f.farmMap a).transplant.Transfer r r := by
  have l : (f.farmMap a).LiftsVal := by
    refine Farm.Map.liftsVal (t := P.job.param) (u := O.job.param) _ f.over
      (y.proper.transport y.charted y.layer.charted y.noble.iso)
      (x.proper.transport x.charted x.layer.charted x.noble.iso)
      (fun _ _ => id) ?_
    intro A c u hu
    obtain ⟨z,rfl⟩ := h A c u
    refine ⟨z,rfl,?_⟩
    change core.proj _ _ ((f.layer.map ≫ P.t).app z) ≠ _ at hu
    rw [f.layer.job_t e] at hu
    exact hu
  obtain ⟨w,hw⟩ := S.hasWidth
  refine l.transfer y.climate x.climate (Y.farm.hrz w) ?_ ?_
  · rw [(f.farmMap a).pull_hrz pg.pos']
    obtain ⟨d,-,t⟩ := x.access g
    obtain ⟨ε,-,h⟩ := t hw
    exact ⟨ε • d,by rwa [map_smul]⟩
  · change r = ((f.layer.e : ℕ) : ℝ) * r
    rw [e]; simp

omit g [ChartedAPI R.k] [GD.TileAPI R.k] [ClimateAPI S] in
lemma yielding_pulled
    (p : Pulled f.layer.map X.jobLift Y.jobLift f.map)
    {d} (h : Y.Yielding d) :
    X.Yielding ((f.farmMap a).transplant.fee d) := by
  obtain ⟨n,hn,L,v,t⟩ := h
  let k := f.farmMap a
  refine ⟨n,hn,L.pull k.gdMap k.away, ?_,
    p.ample x.layer.clean y.layer.clean x.noble y.noble.modest (f.layer.away_job e) t⟩
  change n • -(VDivR.pull k.gdMap k.away d) = _
  rw [← map_neg, ← map_nsmul, v, VDivR.pull_of, VDiv.pull_div]

lemma positive_pulled (pg : P.Gilded) (p : Pulled f.layer.map X.jobLift Y.jobLift f.map) :
    Set.MapsTo (EPicR.pull (f.farmMap a).transplant.map)
      Y.farm.special.gd.positive X.farm.special.gd.positive := by
  obtain ⟨d,h⟩ := y.toPolarized.yielding
  have t := x.yielding_pulled y f a e p h
  obtain ⟨w,hw⟩ := S.hasWidth
  obtain ⟨ε,-,z⟩ := t.aperture x.toValid g hw
  refine GD.positive_pull _ ⟨Y.farm.hrz w - ε • Y.farm.cl d,?_⟩
  let k := f.farmMap a
  have o := k.ok x.climate.good.toRegular y.climate.good.toRegular
  rw [map_sub,map_smul]
  rw [← k.pull_hrz pg.pos',o.cl] at z
  exact z

end Model.Nice

namespace Model.Valid

lemma uniq_rise [ChartedAPI R.k] [LandAPI S] {U : Trait S} {X : Model O T} {Y : Model P U}
    (y : Y.Valid) (x : X.Valid) {a b : X.Map Y} (h : a.layer = b.layer) :
    a = b := by
  have aw : O.job.param.Away P.job.param a.layer.map := by
    intro A z hz
    have e : P.job.param.val (a.layer.map.app z) = O.job.param.val z ^ (a.layer.e : ℕ) := by
      change core.proj R.p _ (P.t.app _) = _
      rw [a.layer.t]
      exact map_pow (core.proj R.p _).hom _ _
    rw [e]
    exact hz.pow _
  have t : X.jobLift.job.Thin :=
    ⟨x.charted.reduced,by rw [← X.generic_job]; exact x.dense⟩
  refine Map.ext h (y.crisp.grip.unique t (X.jobLift.away.comp aw) a.over ?_)
  rw [h]; exact b.over

end Model.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
