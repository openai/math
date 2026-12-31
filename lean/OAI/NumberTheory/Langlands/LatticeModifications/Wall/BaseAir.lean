module

import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Quiescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Base geometry for unary stages

Theater, `Model.climate`, `Model.Valid.crisp`.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed

lemma Layer.generic_job (O : Layer S) : O.generic = O.job.nz :=
  O.generic_eq 0

lemma Model.generic_job (M : Model O T) : M.generic = M.jobLift.job.nz :=
  M.generic_eq

variable [LandAPI S]

namespace Crewed

section
variable {X : Space R.k} {l : ℕ}

private def hush (q : X ⟶ S.inputs) : Reframe l q where
  act _ x _ := x
  app_act _ _ _ := rfl
  map_act _ _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ _ _ := rfl

lemma loft_space (l : ℕ) (hx : Charted X) (q : X ⟶ S.inputs) :
    Charted (Reframe.arrows l q) ∧ IsOpenMap (ptMap (Reframe.src l q)) :=
  (LandAPI.fresh (hush q)).arr hx

lemma loft_normal (l : ℕ) (hx : Charted X) (hn : NormalP X) (q : X ⟶ S.inputs) :
    NormalP (Reframe.arrows l q) :=
  LandAPI.normal (hush q) hx hn

end

lemma Job.dense_up {G : Ground} {X : Job G} {Y : Space G.k}
    (f : Y ⟶ X.space) (d : Dense X.nz) (h : IsOpenMap (ptMap f)) :
    Dense (Job.nz ⟨Y,f ≫ X.t⟩) := by
  rw [show (Job.nz ⟨Y,f ≫ X.t⟩) = ptMap f ⁻¹' X.nz from Job.Lift.nz ⟨Y,f⟩]
  exact d.preimage h

lemma lofty (l : ℕ) : Lofty S l := by
  intro X h q
  have a := loft_space l h.charted q
  exact ⟨a.1, loft_normal l h.charted h.normal q, Job.dense_up _ h.dense a.2⟩

lemma sway_space (T : Trait S) (N : Precision S) {Y : O.job.Lift} (m : ℕ)
    (hy : Charted Y.space) :
    Charted (sway T N Y m) ∧ IsOpenMap (ptMap (vane T N Y m).src) := by
  obtain ⟨h,o,-⟩ := LandAPI.wind (S := S) hy
  obtain ⟨h,o'⟩ := loft_space O.level h (gust T N Y m)
  refine ⟨h,?_⟩
  change IsOpenMap (ptMap (Reframe.src .. ≫ prod.fst ..))
  convert o.comp o' using 1
  exact funext (ptMap_comp _ _)

lemma vane_fine (T : Trait S) (N : Precision S) {Y : O.job.Lift} (m : ℕ)
    (hy : Y.job.Clean) : (vane T N Y m).Fine := by
  obtain ⟨h,o⟩ := sway_space T N m hy.charted
  obtain ⟨c,-,b⟩ := LandAPI.wind (S := S) hy.charted
  exact ⟨⟨h,loft_normal O.level c (b hy.normal) _,Job.dense_up _ hy.dense o⟩, vane_t ..⟩

end Crewed

lemma Layer.Valid.clean (o : O.Valid) : O.job.Clean :=
  ⟨o.charted,o.habit.normal,by rw [← O.generic_job]; exact o.habit.dense⟩

lemma Layer.Valid.theater (o : O.Valid) (T : Trait S) :
    Theater (X := O.job) (O.reframe T) :=
  ⟨o.clean,lofty _,fun _ _ _ => O.t_lift ..⟩

namespace Model

open Langlands

variable {M : Model O T}

lemma theater (c : M.farm.job.Clean) :
    Theater (X := M.farm.job) M.act := by
  refine ⟨c,lofty _,?_⟩
  intro _ a x h
  change O.t.app (M.map.app _) = _
  erw [M.equivariant.act]
  exact O.t_lift ..

lemma Valid.sway (x : M.Valid) (N m) : Charted (Crewed.sway T N M.jobLift m) :=
  (sway_space T N m (Y := M.jobLift) x.charted).1

omit [LandAPI S] in
lemma sp_cart (M : Model O T) :
    IsPullback M.spIncl M.special.map M.map O.spIncl :=
  pb.isPullback ..

variable [ChartedAPI R.k]

lemma Valid.crisp (x : M.Valid) : M.Crisp := by
  have d : Dense M.jobLift.job.nz := by rw [← M.generic_job]; exact x.dense
  constructor
  · exact ⟨x.proper.separated,by rw [← O.generic_job]; exact x.iso⟩
  · have h := (LandAPI.fresh M.act).arr x.charted
    exact ⟨h.1.reduced,Job.dense_up _ d h.2⟩
  · intro N m
    have h := sway_space T N m (Y := M.jobLift) x.charted
    exact ⟨h.1.reduced,Job.dense_up _ d h.2⟩

lemma Valid.loose_of_steps (x : M.Valid) (s : Steps T N M.jobLift) : M.Loose N :=
  x.crisp.loose s

lemma chart_sp (hx : Charted M.space) (o : O.Valid) : Charted M.special.space :=
  hx.pullback o.habit.chart_sp o.charted M.sp_cart

lemma climate (c : M.farm.job.Clean) (o : O.Valid) : M.farm.Climate := by
  have i : ClosedImm M.farm.spIncl := o.habit.closed.base M.sp_cart.flip
  refine ⟨c,LandAPI.fresh M.act,LandAPI.normal M.act c.charted c.normal,
    chart_sp c.charted o,i,?_,?_⟩
  · change Set.range (ptMap M.spIncl) = M.param.sec.zeroSet
    rw [M.sp_cart.range_ptMap, o.habit.range, Set.preimage_compl]
    change M.genericᶜ = _
    rw [M.generic_eq,compl_compl]
  intro W _ u x e
  have t : IsPullback M.farm.gdSp.arr _ _ M.farm.spIncl :=
    M.equivariant_spIncl.cart_of_level rfl
  obtain ⟨a,g,h⟩ := t.exists_lift u x e.symm
  refine ⟨a,h,?_,?_⟩
  · rw [← g]
    ext _ _ : 2
    exact (M.farm.gdSp.tgt _).symm
  · intro Z v b eqn
    have := t.mono_fst_of_mono i.mono
    rw [← cancel_mono M.farm.gdSp.arr, eqn, Category.assoc, g]

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
