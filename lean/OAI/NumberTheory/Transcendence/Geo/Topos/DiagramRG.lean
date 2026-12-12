module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramLinear

/-!
# Sections and Godement resolution of coefficient systems

* `A.globalCx`, with `u.global`.
* `A.god`, `u.god`.
* `A.Rsections`, `u.rg`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Coeffs

variable {I : Type*} {J : Type*} [Category* I] [Category* J]
  {S : Sites J} {T : Sites J} {R : Sites J}
  {K : Type*} {L : Type*} [Ring K] [Ring L]
  {σ : K →+* L} {A : Coeffs S}

open Cx (NatX ScalarF)

/-! ## Sections -/

@[implicit_reducible] def globalCx (A : Coeffs S) : Jᵒᵖ ⥤ Cx where
  obj i := (A.obj i.unop).globalCx
  map f := (A.map f.unop).global
  map_id i := by rw [unop_id, map_id]; rfl
  map_comp f g := by rw [unop_comp, map_comp]; rfl

instance [A.Scalar K] : ScalarF K A.globalCx where
  scalar i := inferInstanceAs ((A.obj i.unop).globalCx.Scalar K)
  linear f := (A.linear_map f.unop).onSection _

namespace Arrow
variable {B : Coeffs T} {C : Coeffs R}

def global (u : A.Arrow B) : NatX A.globalCx B.globalCx where
  app i := (u.app i.unop).global
  naturality f := congrArg CxSh.Arrow.global (u.naturality f.unop)

@[simp] lemma global_id : (id A).global = .id _ := rfl

lemma global_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).global = v.global.comp u.global := rfl

lemma Semilinear.global [A.Scalar K] [B.Scalar L] {u : A.Arrow B}
    (h : u.Semilinear σ) : u.global.Semilinear σ :=
  fun i => (h i.unop).onSection _

lemma Linear.global [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (h : u.Linear K) : u.global.Linear K :=
  h.semi.global

end Arrow

namespace Hom
variable {B : Coeffs S} {C : Coeffs S}

def global (u : A.Hom B) : NatX A.globalCx B.globalCx :=
  u.arrow.global

lemma global_arrow (u : A.Hom B) : u.arrow.global = u.global := rfl

@[simp] lemma global_id : (id A).global = .id _ := rfl

lemma global_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).global = v.global.comp u.global := rfl

lemma Semilinear.global [A.Scalar K] [B.Scalar L] {u : A.Hom B}
    (h : u.Semilinear σ) : u.global.Semilinear σ :=
  fun i => (h i.unop).onSection _

lemma Linear.global [A.Scalar K] [B.Scalar K] {u : A.Hom B}
    (h : u.Linear K) : u.global.Linear K :=
  h.semi.global

end Hom

/-! ## Godement resolution -/

@[implicit_reducible] def god (A : Coeffs S) : Coeffs S where
  obj i := (A.obj i).god
  move f := (A.map f).god.hom
  move_id i := (congrArg CxSh.Arrow.god (A.map_id i)).trans CxSh.Arrow.god_id
  move_comp f g :=
    (congrArg CxSh.Arrow.god (A.map_comp f g)).trans (CxSh.Arrow.god_comp ..)

instance [A.Scalar K] : A.god.Scalar K where
  scalar i := inferInstanceAs ((A.obj i).god.Scalar K)
  linear f := (A.linear_map f).god

lemma god_map {i j} (f : i ⟶ j) : A.god.map f = (A.map f).god := rfl

lemma god_pre (F : I ⥤ J) : (A.pre F).god = A.god.pre F := rfl

namespace Arrow
variable {B : Coeffs T} {C : Coeffs R}

@[implicit_reducible] def god (u : A.Arrow B) : A.god.Arrow B.god where
  app i := (u.app i).god
  naturality f := by rw [god_map, god_map, ← CxSh.Arrow.god_comp,
    ← CxSh.Arrow.god_comp, u.naturality]

lemma god_base (u : A.Arrow B) : u.god.base = u.base := rfl

lemma god_app (u : A.Arrow B) (i) : u.god.app i = (u.app i).god := rfl

@[simp] lemma god_id : (id A).god = .id _ := by
  ext i
  exact CxSh.Arrow.god_id

lemma god_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).god = v.god.comp u.god := by
  ext i
  exact CxSh.Arrow.god_comp (v.app i) (u.app i)

lemma god_pre (u : A.Arrow B) (F : I ⥤ J) :
    (u.pre F).god = u.god.pre F := rfl

lemma Semilinear.god [A.Scalar K] [B.Scalar L] {u : A.Arrow B}
    (h : u.Semilinear σ) : u.god.Semilinear σ :=
  fun i => (h i).god

lemma Linear.god [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (h : u.Linear K) : u.god.Linear K :=
  h.semi.god

end Arrow

namespace Hom
variable {B : Coeffs S} {C : Coeffs S}

def god (u : A.Hom B) : A.god.Hom B.god where
  app i := (u.app i).god
  commute {i j} f p := by
    have h : (B.god.map f).comp (u.app j).god.arrow =
        (u.app i).god.arrow.comp (A.god.map f) := by
      rw [CxSh.Hom.arrow_god, CxSh.Hom.arrow_god]
      exact u.arrow.god.naturality f
    exact eq_of_heq (CxSh.Arrow.congr_heq_app h p)

lemma arrow_god (u : A.Hom B) : u.god.arrow = u.arrow.god := by
  ext i
  exact (u.app i).arrow_god

lemma god_app (u : A.Hom B) (i) : u.god.app i = (u.app i).god := rfl

@[simp] lemma god_id : (id A).god = .id _ := by
  ext i : 1
  exact CxSh.Hom.god_id

lemma god_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).god = v.god.comp u.god := by
  ext i : 1
  exact CxSh.Hom.god_comp (v.app i) (u.app i)

lemma god_pre (u : A.Hom B) (F : I ⥤ J) :
    (u.pre F).god = u.god.pre F := rfl

lemma Semilinear.god [A.Scalar K] [B.Scalar L] {u : A.Hom B}
    (h : u.Semilinear σ) : u.god.Semilinear σ :=
  fun i => (h i).god

lemma Linear.god [A.Scalar K] [B.Scalar K] {u : A.Hom B}
    (h : u.Linear K) : u.god.Linear K :=
  h.semi.god

@[simp] lemma god_zero : (0 : A.Hom B).god = 0 :=
  Hom.ext fun _ => CxSh.Hom.god_zero

lemma god_add (u v : A.Hom B) : (u + v).god = u.god + v.god :=
  Hom.ext fun i => CxSh.Hom.god_add (u.app i) (v.app i)

end Hom

lemma god_smulMap [A.Scalar K] (r : K) :
    (A.smulMap r).god = A.god.smulMap r :=
  Hom.ext fun i => CxSh.god_smulMap (A.obj i) r

def augment (A : Coeffs S) : A.Hom A.god where
  app i := (A.obj i).augment
  commute f p := eq_of_heq (CxSh.Arrow.congr_heq_app (A.map f).augment.symm p)

lemma augment_linear [A.Scalar K] : A.augment.Linear K :=
  fun _ => CxSh.augment_linear _

lemma Arrow.augment {B : Coeffs T} (u : A.Arrow B) :
    B.augment.arrow.comp u = u.god.comp A.augment.arrow := by
  ext i
  exact (u.app i).augment

lemma Hom.augment {B : Coeffs S} (u : A.Hom B) :
    B.augment.comp u = u.god.comp A.augment :=
  Hom.ext fun i => (u.app i).augment

/-! ## Hypercohomology -/

-- Keep a shallow syntactic form directly via CxSh.rg to help defeq.
@[implicit_reducible] def Rsections (A : Coeffs S) : Jᵒᵖ ⥤ Cx where
  obj i := (A.obj i.unop).Rsections
  map f := (A.map f.unop).rg
  map_id i := by rw [unop_id, map_id, CxSh.Arrow.rg_id]; rfl
  map_comp f g := by rw [unop_comp, map_comp, CxSh.Arrow.rg_comp]; rfl

instance [A.Scalar K] : ScalarF K A.Rsections where
  scalar i := inferInstanceAs ((A.obj i.unop).Rsections.Scalar K)
  linear f := (A.linear_map f.unop).rg

lemma Rsections_eq (A : Coeffs S) : A.Rsections = A.god.globalCx := rfl

lemma Rsections_obj (A : Coeffs S) (i) :
    A.Rsections.obj i = (A.obj i.unop).Rsections := rfl

lemma Rsections_map (A : Coeffs S) {i j} (f : i ⟶ j) :
    A.Rsections.map f = (A.map f.unop).rg := rfl

lemma Rsections_pre (A : Coeffs S) (F : I ⥤ J) :
    (A.pre F).Rsections = F.op ⋙ A.Rsections := rfl

def intoRsections (A : Coeffs S) : NatX A.globalCx A.Rsections where
  app i := (A.obj i.unop).intoRsections
  naturality f := (A.map f.unop).intoRsections.symm

lemma intoRsections_linear [A.Scalar K] : A.intoRsections.Linear K :=
  fun _ => CxSh.intoRsections_linear _

namespace Arrow
variable {B : Coeffs T} {C : Coeffs R}

def rg (u : A.Arrow B) : NatX A.Rsections B.Rsections where
  app i := (u.app i.unop).rg
  naturality f := by
    rw [Rsections_map, Rsections_map,
      ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, u.naturality]

lemma rg_app (u : A.Arrow B) (i) : u.rg.app i = (u.app i.unop).rg := rfl

@[simp] lemma rg_id : (id A).rg = .id _ :=
  NatX.ext fun _ => CxSh.Arrow.rg_id

lemma rg_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).rg = v.rg.comp u.rg :=
  NatX.ext fun i => CxSh.Arrow.rg_comp (v.app i.unop) (u.app i.unop)

lemma rg_pre (u : A.Arrow B) (F : I ⥤ J) :
    (u.pre F).rg = u.rg.whisker F.op := rfl

lemma Semilinear.rg [A.Scalar K] [B.Scalar L] {u : A.Arrow B}
    (h : u.Semilinear σ) : u.rg.Semilinear σ :=
  fun i => (h i.unop).rg

lemma Linear.rg [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (h : u.Linear K) : u.rg.Linear K :=
  fun i => (h i.unop).rg

lemma intoRsections (u : A.Arrow B) :
    B.intoRsections.comp u.global = u.rg.comp A.intoRsections :=
  NatX.ext fun i => (u.app i.unop).intoRsections

end Arrow

namespace Hom
variable {B : Coeffs S} {C : Coeffs S}

def rg (u : A.Hom B) : NatX A.Rsections B.Rsections where
  app i := (u.app i.unop).rg
  naturality f := by
    rw [Rsections_map, Rsections_map, ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
      ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp, u.naturality]

lemma rg_app (u : A.Hom B) (i) : u.rg.app i = (u.app i.unop).rg := rfl

@[simp] lemma rg_id : (id A).rg = .id _ :=
  NatX.ext fun _ => CxSh.Hom.rg_id

lemma rg_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).rg = v.rg.comp u.rg :=
  NatX.ext fun i => CxSh.Hom.rg_comp (v.app i.unop) (u.app i.unop)

lemma rg_pre (u : A.Hom B) (F : I ⥤ J) :
    (u.pre F).rg = u.rg.whisker F.op := rfl

lemma Semilinear.rg [A.Scalar K] [B.Scalar L] {u : A.Hom B}
    (h : u.Semilinear σ) : u.rg.Semilinear σ :=
  fun i => (h i.unop).rg

lemma Linear.rg [A.Scalar K] [B.Scalar K] {u : A.Hom B}
    (h : u.Linear K) : u.rg.Linear K :=
  fun i => (h i.unop).rg

lemma intoRsections (u : A.Hom B) :
    B.intoRsections.comp u.global = u.rg.comp A.intoRsections :=
  NatX.ext fun i => (u.app i.unop).intoRsections

lemma rg_arrow (u : A.Hom B) : u.arrow.rg = u.rg :=
  NatX.ext fun i => (u.app i.unop).rg_arrow

@[simp] lemma rg_zero : (0 : A.Hom B).rg = 0 :=
  NatX.ext fun _ => CxSh.Hom.rg_zero

lemma rg_add (u v : A.Hom B) : (u + v).rg = u.rg + v.rg :=
  NatX.ext fun i => CxSh.Hom.rg_add (u.app i.unop) (v.app i.unop)

end Hom

lemma rg_smulMap_app [A.Scalar K] (r : K) (i) :
    (A.smulMap r).rg.app i = (A.Rsections.obj i).smulMap r :=
  CxSh.rg_smulMap (A.obj i.unop) r

lemma rg_preMap (A : Coeffs S) {F G : I ⥤ J} (u : F ⟶ G) :
    (A.preMap u).rg = NatX.ofNatTrans
      (Functor.whiskerRight (NatTrans.op u) A.Rsections) := rfl

end OAI.NumberTheory.Transcendence.Coeffs
