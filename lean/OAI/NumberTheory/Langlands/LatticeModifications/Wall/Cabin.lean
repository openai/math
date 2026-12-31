module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Jolt
public import OAI.NumberTheory.Langlands.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Current.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loft

/-!
# Geometry of animator families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space
namespace Reframe

variable {X Y : Space R.k}

/-- Dummy reframe to use arrow-space geometry. -/
def placid (l : ℕ∞) (q : X ⟶ S.inputs) : Reframe l q where
  act _ x _ := x
  app_act _ _ _ := rfl
  map_act _ _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ _ _ := rfl

lemma buoyant [ChartedAPI R.k] [LandAPI S]
    (l : ℕ) (q : X ⟶ S.inputs) : Buoyant (src l q) := by
  apply Buoyant.of_cart
  intro V b hc
  let P := placid l (b ≫ q)
  let a : P.gd.arr ⟶ arrows l q :=
    { app := fun x => ⟨b.app x.src, x.actor, x.fits⟩
      naturality := fun φ x => Arrow.ext (b.naturality φ x.src) rfl }
  refine ⟨_, a, P.gd.src, ?_, ?_⟩
  · refine isPullback_of_app rfl ?_ ?_
    · intro _ _ _ h h'
      have k := congrArg Arrow.actor h
      exact Arrow.ext h' k
    · intro A x y e
      have h : x.actor.Fits (q.app (b.app y)) := by rw [← e]; exact x.fits
      exact ⟨⟨y, x.actor, h⟩, Arrow.ext e.symm rfl, rfl⟩
  · have f := LandAPI.fresh P
    have g := f.base .of_id_fst hc
    exact ⟨g.1, g.2, f.fiber .of_id_fst hc, LandAPI.normal P hc⟩

end Reframe

namespace Current

abbrev Valve (S : Shape R) :=
  Σ j : S.Panel, (S.Seat j × S.Seat j) ⊕ S.Seat j

variable {l : ℕ∞} {X : Space R.k} (C : Current S l X)

abbrev vent := Reframe.arrows l C.q ×ₛ R.meadow (Valve S)

def impel {A : R.Alg} (x : C.vent A) : S.Animator l A where
  a := x.1.actor
  x j i k := x.2 ⟨j, .inl (i, k)⟩
  r j i := x.2 ⟨j, .inr i⟩

def det {A} (x : C.vent A) : R.Coord A :=
  ∏ j, ((C.impel x).mat C.pos (C.d.app x.1.src) j).det

set_option backward.isDefEq.respectTransparency.types false in
def reg : C.vent ⟶ R.line where
  app := C.det
  naturality {A B} φ x := by
    change _ = (core.map R.p φ).hom.toRingHom (∏ j, _)
    rw [map_prod, det]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [RingHom.map_det, Animator.mat_map, ← C.d.naturality]
    rfl

def nozzle : C.arr ⟶ C.vent where
  app x :=
    (⟨x.x, x.u.a, x.fit.1⟩, fun ⟨j, v⟩ => Sum.elim (fun p => x.u.x j p.1 p.2) (x.u.r j) v)
  naturality _ _ := Prod.ext rfl (funext fun | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => rfl)

lemma nozzle_open : OpenImm C.nozzle := by
  refine Ground.openImm_of_unit C.nozzle ?_ C.reg ?_
  · intro A x y h
    have h₁ := congrArg (fun z => z.1.src) h
    have h₂ := congrArg C.impel h
    exact Arrow.ext h₁ h₂
  · intro A x
    change _ ↔ IsUnit (C.det x)
    simp only [det, IsUnit.prod_iff, Finset.mem_univ, true_implies,
      ←Matrix.isUnit_iff_isUnit_det]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.fit.2
    · intro h
      exact ⟨⟨x.1.src, C.impel x, x.1.fits, h⟩, Prod.ext rfl
        (funext fun | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => rfl)⟩

lemma buoyant [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround]
    {n : ℕ} (C : Current S n X) : Buoyant C.src :=
  C.nozzle_open.buoyant.comp
    (((R.meadow_buoyant (Valve S)).prod_fst _).comp (Reframe.buoyant n C.q))

end Current

lemma Silo.buoyant [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround]
    {O : Layer S} {C : Air S O.level} (M : Silo O C) :
    Buoyant M.farm.gd.src :=
  C.toCurrent.buoyant.base (pb.isPullback C.gd.src M.t)

namespace Needle

variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S} {f : Fan S}
    (P : Needle O hl T f) (N : Precision S)

set_option backward.isDefEq.respectTransparency.types false in
def gust : Current S O.level (P.space ×ₛ S.inputs) where
  pos := hl
  q :=
    { app := fun x => T.adjust N (P.sil.t.app x.1) x.2
      naturality := by
        intro A B φ x
        change T.adjust _ (P.sil.t.app (P.space.map φ x.1)) _ = _
        rw [T.map_adjust, P.sil.t.naturality]
        rfl }
  d := prod.fst ≫ P.sil.t ≫ f.d
  dvd _ _ := f.gnat_sq_dvd_adjust ..

def rockIso : P.rock N ≅ (P.gust N).arr where
  hom :=
    { app := fun z => ⟨(z.x, z.e), z.a, z.visit⟩
      naturality := fun _ _ => rfl }
  inv :=
    { app := fun z => ⟨z.x.1, z.x.2, z.u, z.fit⟩
      naturality := fun _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma buoyant_root [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] :
    Buoyant (P.root N) :=
  (Buoyant.of_isIso (P.rockIso N).hom).comp
    ((P.gust N).buoyant.comp (S.inputs_buoyant.prod_fst _))

end Needle

theorem rockAPI [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] : RockAPI S where
  rocking P N :=
    { airy := P.sil.buoyant.fresh.toAiry
      open_map := fun sq hc =>
        ⟨(P.buoyant_root N sq hc).charted, (P.buoyant_root N sq hc).isOpenMap⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
# Climate on a needle
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Crewed Space

/-- Geometric inputs about products and the parameter line. -/
class TerrainAPI (S : Shape R) : Prop where
  nz (X : Job R.toGround) : X.nz = ptMap X.t ⁻¹' R.generic
  normal (f : Fan S) {X : Space R.k} : Charted X → NormalP X → NormalP (X ×ₛ f.land)
  dense {X Y : Space R.k} {s : Set X.Pt} : Charted X → Charted Y →
    Dense s → Dense (ptMap (prod.fst (Y := Y)) ⁻¹' s)
  pure {X Y : Space R.k} {d e : ℕ} : Charted X → Charted Y →
    PureDim X d → PureDim Y e → PureDim (X ×ₛ Y) (d+e)

namespace Silo

open Langlands

variable {O : Layer S} {C : Air S O.level} (M : Silo O C)

/-- All animators agree with special actors along the special fibre. -/
def Cooled : Prop :=
  ∀ {A} (a : C.arr A) (x : M.sp A) h, ∃ ha : a.u.a.Fits 0,
    (M.spAct.act a.u.a x ha).1 = M.wind.act a x.1 h

lemma mirrors (h : M.Cooled) : M.farm.Mirrors := by
  intro W _ u x eq
  have hu {A} (y : W A) : (x.app y).1 = (u.app y).1.2 :=
    congrArg (fun f => f.app y) eq
  have go {A} (y : W A) : ∃ ha : (u.app y).1.1.u.a.Fits 0,
      (M.spAct.act _ (x.app y) ha).1 = M.gd.tgt.app (u.app y) := by
    obtain ⟨ha, e⟩ := h (u.app y).1.1 (x.app y) (by rw [hu]; exact (u.app y).2)
    exact ⟨ha, e.trans (M.wind.act_congr rfl (hu y))⟩
  let a : W ⟶ M.special.gd.arr :=
    { app := fun y => ⟨x.app y, (u.app y).1.1.u.a, (go y).choose⟩
      naturality := fun φ y => Reframe.Arrow.ext (x.naturality φ y)
        (congrArg (fun v => v.1.1.u.a) (u.naturality φ y)) }
  refine ⟨a, rfl, ?_, ?_⟩
  · exact Space.hom_ext (fun _ y => (go y).choose_spec)
  · intro Z v b eq
    apply Space.hom_ext
    intro A z
    have e : u.app (v.app z) = M.castSp.app (b.app z) :=
      congrArg (fun f => f.app z) eq.symm
    exact Reframe.Arrow.ext
      (Subtype.ext ((hu _).trans (congrArg (fun v => v.1.2) e)))
      (congrArg (fun v => v.1.1.u.a) e)

lemma nz [TerrainAPI S] :
    M.farm.job.nz = ptMap M.map ⁻¹' O.generic := by
  rw [TerrainAPI.nz (S := S)]
  change ptMap (M.map ≫ O.t) ⁻¹' _ = _
  rw [ptMap_comp', Set.preimage_comp]
  rfl

lemma climate [ChartedAPI R.k] [TerrainAPI S] [LandAPI S] [FloatAPI R.toGround]
    (h : M.Cooled) (hc : M.farm.job.Clean) (hv : O.Valid) :
    M.farm.Climate where
  toClean := hc
  fresh := M.buoyant.fresh
  normal_arr := (M.buoyant.floats hc.charted).normal hc.normal
  sp := hc.charted.pullback hv.habit.chart_sp hv.charted M.cart
  closed := ChartedAPI.closed_base hv.habit.closed M.cart.flip
  range := by
    rw [M.cart.range_ptMap, hv.habit.range, Set.preimage_compl]
    erw [← M.nz, Job.nz, compl_compl]
    rfl
  mirrors := M.mirrors h

end Silo

namespace Fan

variable (f : Fan S) (O : Layer S)

/-- Total job at a layer. -/
def baseJob : Job R.toGround where
  space := O.space ×ₛ f.land
  t := prod.fst ≫ O.t

variable [TerrainAPI S]

lemma base_nz :
    (f.baseJob O).nz = ptMap prod.fst ⁻¹' O.generic := by
  rw [TerrainAPI.nz (S := S)]
  change ptMap (prod.fst ≫ O.t) ⁻¹' _ = _
  simp only [ptMap_comp', Set.preimage_comp]
  rfl

variable {O} [VistaAPI S] [LandAPI S]

lemma base_clean [ChartedAPI R.k] (h : O.Valid) :
    (f.baseJob O).Clean where
  charted := h.charted.prod (VistaAPI.vista f).charted
  normal := TerrainAPI.normal _ h.charted h.habit.normal
  dense := by
    rw [base_nz]
    exact TerrainAPI.dense (S := S) h.charted (VistaAPI.vista f).charted h.habit.dense

lemma base_pure (h : O.Valid) :
    PureDim (f.baseJob O).space (O.raw + S.dim + 1) := by
  rw [add_right_comm]
  have v := VistaAPI.vista f
  exact TerrainAPI.pure (S := S) h.charted v.charted h.habit.pure v.pure

end Fan

namespace Needle

variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S} {f : Fan S}
    (P : Needle O hl T f)

def lift : (f.baseJob O).Lift := ⟨P.space, P.base⟩

namespace Sound

variable {P} {N : Precision S} [TerrainAPI S]

lemma clean (h : P.Sound N) : P.farm.job.Clean where
  charted := h.charted
  normal := h.normal
  dense := by
    rw [P.sil.nz]
    exact h.dense

lemma noble (h : P.Sound N) : P.lift.Noble where
  toClean := h.clean
  proper := h.proper
  iso := by rw [f.base_nz]; exact h.iso
  ample := by
    obtain ⟨L, hL⟩ := h.ample
    exact ⟨L.pull (GD.fromDiscrete _ (𝟙 _)) (fun _ _ hx => hx), hL⟩

end Sound
end Needle

theorem loftAPI [ChartedAPI R.k] [LandAPI S] [FloatAPI R.toGround] [VistaAPI S]
    [TerrainAPI S] [DeltaAPI R.toGround] : LoftAPI S where
  climate h := Silo.climate _ (fun a x g => h.special a x.1 g x.2) h.clean h.layer
  pure h := h.noble.pure_dim (Fan.base_clean _ h.layer) (Fan.base_pure _ h.layer)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
