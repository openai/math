module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCup
import OAI.NumberTheory.Transcendence.Geo.Betti.Admission

/-!
# De Rham and singular cohomology

* `Betti.qiso_restrictSmooth` is unconditional; also relative.
* `Analytic.Form.integration X` is the map from smooth de Rham to smooth singular cochains,
  with relative version `relIntegration`.
* Assembly node `Analytic.DrCmp` packages: for metrizable complex manifolds,
  integration is a quasi-isomorphism and on cohomology respects cup products
  (absolute-absolute and relative-absolute).
* With that input, `Analytic.Form.drIso X i` is the ℂ-linear iso, characterized
  by integration after restriction to smooth simplices. Likewise `Analytic.Form.relDrIso`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Function

namespace Betti

open Analytic

variable (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] [Plots X]
  {D : Type} [TopologicalSpace D] [Plots D]
  {i j k : ℤ}

/-- Cup product on smooth singular cochains. -/
abbrev smoothCup : Cx.Pairing (smoothCochain ℂ X) (smoothCochain ℂ X) (smoothCochain ℂ X) :=
  SS.cupMul (smoothSing X) ℂ

lemma restrictSmooth_cup :
    (cupMul X ℂ).Maps (smoothCup X) (restrictSmooth ℂ X)
      (restrictSmooth ℂ X) (restrictSmooth ℂ X) :=
  SS.cup_pull _ (smoothTest X).run

lemma restrictSmooth_cupH (h : i+j=k) (x : cohom ℂ X i) (y : cohom ℂ X j) :
    (restrictSmooth ℂ X).H k (cupH h x y) =
      (smoothCup X).H h ((restrictSmooth ℂ X).H i x) ((restrictSmooth ℂ X).H j y) :=
  (restrictSmooth_cup X).H h x y

lemma qiso_restrictSmooth [CManifold X] [MetrizableSpace X] :
    (restrictSmooth A X).Qiso :=
  (smoothTest_good X).qiso_incl

variable {X} (f : C(D,X)) (hf : ∀ x, SmoothAt f x)

lemma smoothPull_cup :
    (smoothCup X).Maps (smoothCup D) (smoothPull ℂ f hf)
      (smoothPull ℂ f hf) (smoothPull ℂ f hf) :=
  SS.cup_pull _ (smoothMap f hf).app

abbrev relSmoothCupLeft :
    Cx.Pairing (relSmoothCochain ℂ f hf) (smoothCochain ℂ X)
      (relSmoothCochain ℂ f hf) :=
  (smoothPull_cup f hf).relLeft

lemma relRestrictSmooth_cupLeft :
    (relCupLeftMul f ℂ).Maps (relSmoothCupLeft f hf)
      (relRestrictSmooth ℂ f hf) (restrictSmooth ℂ X) (relRestrictSmooth ℂ f hf) := by
  have e := (restrictSmooth_pull ℂ f hf).symm
  exact (cup_pull _ f).maps_relLeft (smoothPull_cup f hf)
    (restrictSmooth_cup X) (restrictSmooth_cup D) e e e

lemma relRestrictSmooth_cupLeftH (h : i+j=k) (x : relCohom ℂ f i) (y : cohom ℂ X j) :
    (relRestrictSmooth ℂ f hf).H k (relCupLeftH h x y) =
      (relSmoothCupLeft f hf).H h ((relRestrictSmooth ℂ f hf).H i x)
        ((restrictSmooth ℂ X).H j y) :=
  (relRestrictSmooth_cupLeft f hf).H h x y

lemma qiso_relRestrictSmooth [CManifold X] [MetrizableSpace X]
    [CManifold D] [MetrizableSpace D] :
    (relRestrictSmooth A f hf).Qiso :=
  Cx.fiber.qiso_map _ (qiso_restrictSmooth A X) (qiso_restrictSmooth A D)

end Betti

namespace Analytic

open Betti
open Cx.fiber

lemma sqH {A : Cx} {B : Cx} {B' : Cx} {C : Cx}
    {f : A ⟶ₖ B} {g : B ⟶ₖ C} {f' : A ⟶ₖ B'} {g' : B' ⟶ₖ C}
    (e : g.comp f = g'.comp f') {i} (x : A.H i) :
    g.H i (f.H i x) = g'.H i (f'.H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, e, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

namespace Form

variable (X : Type) [TopologicalSpace X] [Plots X]
  {D : Type} [TopologicalSpace D] [Plots D] {i j k : ℤ}

/-- Integration as a cochain map. -/
def integration : cx X ⟶ₖ smoothCochain ℂ X where
  f i := ((integralCochain i).comp val).toAddMonoidHom
  comm e α := d_integralCochain e (val α)

lemma integration_linear : (integration X).Linear ℂ :=
  fun i c x => ((integralCochain i).comp val).map_smul c x

lemma integration_bar :
    (integration X).comp barCx =
      (SS.post (smoothSing X) (starRingEnd ℂ).toAddMonoidHom).comp (integration X) :=
  Cx.Hom.ext fun i x => integralCochain_bar i (val x)

variable {X} (f : C(D,X)) (hf : ∀ x, SmoothAt f x)

lemma integration_f (x : (cx X).E i) :
    (integration X).f i x = integralCochain i (val x) := rfl

lemma integration_term (i) (α : Form X) :
    (integration X).f i (term i α) = integralCochain i α := by
  rw [integration_f, val_term, integralCochain_proj_self]

lemma integration_cls (i) {α : Form X} (h : d α = 0) :
    (integration X).H i (cls i α) = integralClass i α := by
  rw [cls, Cx.Hom.H_cl _ (cycle_term _ h), integration_term]
  rfl

/-- Pullback of global forms. -/
abbrev pullGlobalCx : cx X ⟶ₖ cx D :=
  pullCx f (fun x _ => hf x) (fun _ _ => trivial)

lemma pullGlobalCx_term (i : ℤ) (α : Form X) :
    (pullGlobalCx f hf).f i (term i α) = term i (pullGlobal f hf α) :=
  pullCx_term f (U := ⊤) (V := ⊤) (fun x _ => hf x) (fun _ _ => trivial) i α

lemma integration_pull :
    (integration D).comp (pullGlobalCx f hf) =
      (smoothPull ℂ f hf).comp (integration X) :=
  Cx.Hom.ext fun i x => (smoothPull_integralCochain f hf i (val x)).symm

/-! ### Relative de Rham cochains -/

abbrev relCx := Cx.fiber (pullGlobalCx f hf)

lemma pullGlobalCx_cup :
    (cup X).Maps (cup D) (pullGlobalCx f hf) (pullGlobalCx f hf) (pullGlobalCx f hf) :=
  pullCx_cup ..

abbrev relCup : Cx.Pairing (relCx f hf) (cx X) (relCx f hf) :=
  (pullGlobalCx_cup f hf).relLeft

instance {X : Type*} {Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {U : Opens X} {V : Opens Y} (g : X → Y) (hg : SmoothOn g U) (mg : Set.MapsTo g U V) :
    Fact ((pullCx g hg mg).Linear ℂ) := ⟨pullCx_linear _ _ _⟩

instance : Fact ((pullGlobalCx f hf).Linear ℂ) :=
  ⟨pullCx_linear f (U := ⊤) (V := ⊤) (fun x _ => hf x) (fun _ _ => trivial)⟩

lemma relCup_bilinear : (relCup f hf).Bilinear ℂ :=
  (pullGlobalCx_cup f hf).bilinear_relLeft cup_bilinear cup_bilinear

def relIntegration : relCx f hf ⟶ₖ relSmoothCochain ℂ f hf :=
  Cx.fiber.map _ _ (integration_pull f hf).symm

lemma relIntegration_linear : (relIntegration f hf).Linear ℂ :=
  linear_map _ _ _ (integration_linear _) (integration_linear _)

def relTerm (i) (α : Form X) (β : Form D) : (relCx f hf).E i :=
  mk (term i α) (term (i-1) β)

def relCls (i) (α : Form X) (β : Form D) : (relCx f hf).H i :=
  (relCx f hf).cl (relTerm f hf i α β)

lemma relIntegration_term (i) (α : Form X) (β : Form D) :
    (relIntegration f hf).f i (relTerm f hf i α β) =
      relIntegralCochain f hf i α β :=
  Cx.fiber.ext (integration_term i α) (integration_term (i-1) β)

lemma d_relTerm (e : i+1=j) (α : Form X) (β : Form D) :
    (relCx f hf).d e (relTerm f hf i α β) =
      relTerm f hf j (d α) (pullGlobal f hf α - d β) := by
  obtain rfl : i = j-1 := by omega
  refine Cx.fiber.ext (d_term e α) ?_
  rw [relTerm, snd_d, Cx.reindex_refl, fst_mk, snd_mk, d_term,
    pullGlobalCx_term, relTerm, snd_mk, map_sub]

variable {f hf} {α : Form X} {β : Form D}

lemma cycle_relTerm (i) (h : d α = 0) (g : pullGlobal f hf α = d β) :
    (relCx f hf).Cycle (relTerm f hf i α β) := by
  rw [Cx.Cycle, d_relTerm, h, g, sub_self, relTerm, map_zero, map_zero]
  rfl

lemma relIntegration_cls (i) (h : d α = 0) (g : pullGlobal f hf α = d β) :
    (relIntegration f hf).H i (relCls f hf i α β) =
      relIntegralClass f hf i α β := by
  rw [relCls, Cx.Hom.H_cl _ (cycle_relTerm _ h g), relIntegration_term]
  rfl

lemma relCup_cls (e : i+j=k) (h : d α = 0) (g : pullGlobal f hf α = d β)
    {γ : Form X} (deg : γ.HasDeg j) (h' : d γ = 0) :
    (relCup f hf).H e (relCls f hf i α β) (cls j γ) =
      relCls f hf k (α * γ) (β * pullGlobal f hf γ) := by
  rw [relCls, cls, relCls,
    Cx.Pairing.H_cl _ _ (cycle_relTerm _ h g) (cycle_term _ h')]
  congr 1
  refine Cx.fiber.ext (deg.term_mul_left e α).symm ?_
  change (cup D).f (by omega : i-1+j=k-1) _ ((pullGlobalCx f hf).f j (term j γ)) = _
  rw [pullGlobalCx_term]
  exact ((deg.pull _ _).term_mul_left _ β).symm

end Form

/-! ### Comparison input -/

open Form

/-- Smooth de Rham comparison via integration. -/
class DrCmp : Prop where
  qiso (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X] :
    (integration X).Qiso
  maps_cup {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
    {i j k : ℤ} (h : i+j=k) (x : (cx X).H i) (y : (cx X).H j) :
    (integration X).H k ((Form.cup X).H h x y) =
      (smoothCup X).H h ((integration X).H i x) ((integration X).H j y)
  maps_relCup {X D : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
    [TopologicalSpace D] [Plots D] [CManifold D] [MetrizableSpace D]
    {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {i j k : ℤ} (h : i+j=k) (x : (relCx f hf).H i) (y : (cx X).H j) :
    (relIntegration f hf).H k ((Form.relCup f hf).H h x y) =
      (relSmoothCupLeft f hf).H h ((relIntegration f hf).H i x) ((integration X).H j y)

namespace Form

variable [DrCmp] (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
  {D : Type} [TopologicalSpace D] [Plots D] [CManifold D] [MetrizableSpace D] {i j k : ℤ}

/-- Smooth de Rham isomorphism. -/
def drIso (i) : (cx X).H i ≃ₗ[ℂ] cohom ℂ X i :=
  (LinearEquiv.ofBijective ((integration X).HLinear (integration_linear X) i)
    (DrCmp.qiso X i)).trans
    (LinearEquiv.ofBijective ((restrictSmooth ℂ X).HLinear (restrictSmooth_linear ℂ) i)
      (qiso_restrictSmooth ℂ X i)).symm

variable {X} (f : C(D,X)) (hf : ∀ x, SmoothAt f x)

lemma eq_drIso_iff (x : (cx X).H i) (a : cohom ℂ X i) :
    a = drIso X i x ↔ (restrictSmooth ℂ X).H i a = (integration X).H i x := by
  rw [drIso, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
  rfl

lemma restrictSmooth_drIso (x : (cx X).H i) :
    (restrictSmooth ℂ X).H i (drIso X i x) = (integration X).H i x :=
  (eq_drIso_iff _ _).mp rfl

lemma eq_drIso_cls_iff {α : Form X} (h : d α = 0) (a : cohom ℂ X i) :
    a = drIso X i (cls i α) ↔ (restrictSmooth ℂ X).H i a = integralClass i α := by
  rw [eq_drIso_iff, integration_cls _ h]

lemma restrictSmooth_drIso_cls (i) {α : Form X} (h : d α = 0) :
    (restrictSmooth ℂ X).H i (drIso X i (cls i α)) = integralClass i α :=
  (eq_drIso_cls_iff h _).mp rfl

lemma drIso_pull (x : (cx X).H i) :
    drIso D i ((pullGlobalCx f hf).H i x) = pullH ℂ f i (drIso X i x) := by
  symm
  rw [eq_drIso_iff, pullH_apply, sqH (restrictSmooth_pull ℂ f hf),
    sqH (integration_pull f hf), restrictSmooth_drIso]

lemma drIso_bar (x : (cx X).H i) :
    drIso X i (barCx.H i x) =
      (post X (starRingEnd ℂ).toAddMonoidHom).H i (drIso X i x) := by
  symm
  rw [eq_drIso_iff, sqH (restrictSmooth_post _), sqH (integration_bar X),
    restrictSmooth_drIso]

lemma drIso_cup (e : i+j=k) (x : (cx X).H i) (y : (cx X).H j) :
    drIso X k ((cup X).H e x y) = cupH e (drIso X i x) (drIso X j y) := by
  symm
  rw [eq_drIso_iff, DrCmp.maps_cup, restrictSmooth_cupH,
    restrictSmooth_drIso, restrictSmooth_drIso]

lemma drIso_const (a : ℂ) : drIso X 0 (cls 0 (a • 1)) = constClass X a := by
  symm
  rw [eq_drIso_cls_iff (by simp), integralClass, integralCochain_const,
    ← cl_aug, Cx.Hom.H_cl _ (cycle_aug _)]
  rfl

lemma drIso_one : drIso X 0 (cls 0 1) = constClass X 1 := by
  simpa using (drIso_const (X := X) 1)

lemma qiso_relIntegration : (relIntegration f hf).Qiso :=
  qiso_map _ (DrCmp.qiso X) (DrCmp.qiso D)

/-- Relative smooth de Rham isomorphism. -/
def relDrIso (i) : (relCx f hf).H i ≃ₗ[ℂ] relCohom ℂ f i :=
  (LinearEquiv.ofBijective
    ((relIntegration f hf).HLinear (relIntegration_linear f hf) i)
    (qiso_relIntegration f hf i)).trans
    (LinearEquiv.ofBijective
      ((relRestrictSmooth ℂ f hf).HLinear (relRestrictSmooth_linear f hf ℂ) i)
      (qiso_relRestrictSmooth ℂ f hf i)).symm

variable {f hf} {α : Form X} {β : Form D}

lemma eq_relDrIso_iff (x : (relCx f hf).H i) (a : relCohom ℂ f i) :
    a = relDrIso f hf i x ↔
      (relRestrictSmooth ℂ f hf).H i a = (relIntegration f hf).H i x := by
  rw [relDrIso, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
  rfl

lemma restrictSmooth_relDrIso (x : (relCx f hf).H i) :
    (relRestrictSmooth ℂ f hf).H i (relDrIso f hf i x) = (relIntegration f hf).H i x :=
  (eq_relDrIso_iff _ _).mp rfl

lemma eq_relDrIso_cls_iff (h : d α = 0) (g : pullGlobal f hf α = d β)
    (a : relCohom ℂ f i) :
    a = relDrIso f hf i (relCls f hf i α β) ↔
      (relRestrictSmooth ℂ f hf).H i a = relIntegralClass f hf i α β := by
  rw [eq_relDrIso_iff, relIntegration_cls _ h g]

lemma restrictSmooth_relDrIso_cls (i) (h : d α = 0) (g : pullGlobal f hf α = d β) :
    (relRestrictSmooth ℂ f hf).H i (relDrIso f hf i (relCls f hf i α β)) =
      relIntegralClass f hf i α β :=
  (eq_relDrIso_cls_iff h g _).mp rfl

lemma relDrIso_cup (e : i+j=k) (x : (relCx f hf).H i) (y : (cx X).H j) :
    relDrIso f hf k ((relCup f hf).H e x y) =
      relCupLeftH e (relDrIso f hf i x) (drIso X j y) := by
  symm
  rw [eq_relDrIso_iff, DrCmp.maps_relCup, relRestrictSmooth_cupLeftH,
    restrictSmooth_relDrIso, restrictSmooth_drIso]

/-- Compatibility of relative integration with multiplying by an absolute class. -/
lemma restrictSmooth_cup_eq_relIntegralClass
    (e : i+j=k) (h : d α = 0) (g : pullGlobal f hf α = d β)
    {γ : Form X} (deg : γ.HasDeg j) (h' : d γ = 0)
    {a : relCohom ℂ f i}
    (ha : (relRestrictSmooth ℂ f hf).H i a = relIntegralClass f hf i α β)
    {b : cohom ℂ X j}
    (hb : (restrictSmooth ℂ X).H j b = integralClass j γ) :
    (relRestrictSmooth ℂ f hf).H k (relCupLeftH e a b) =
      relIntegralClass f hf k (α * γ) (β * pullGlobal f hf γ) := by
  rw [(eq_relDrIso_cls_iff h g _).mpr ha, (eq_drIso_cls_iff h' _).mpr hb,
    ← relDrIso_cup, relCup_cls e h g deg h']
  apply restrictSmooth_relDrIso_cls
  · simp [d_mul, h, h']
  · have hγ : d (pullGlobal f hf γ) = 0 :=
      (d_pull (f := f) (U := ⊤) (V := ⊤) (hf := fun x _ => hf x)
        (mf := fun _ _ => trivial) γ).trans ((congrArg (pullGlobal f hf) h').trans (map_zero _))
    simp [d_mul, hγ, g]

lemma π_relDrIso (x : (relCx f hf).H i) :
    πH ℂ f i (relDrIso f hf i x) =
      drIso X i ((π (pullGlobalCx f hf)).H i x) := by
  rw [eq_drIso_iff, πH_apply, sqH (π_map _ _ (restrictSmooth_pull ℂ f hf).symm).symm,
    sqH (π_map _ _ (integration_pull f hf).symm).symm,
    ← relRestrictSmooth, ← relIntegration, restrictSmooth_relDrIso]

lemma relDrIso_δ (e : i+1=j) (x : (cx D).H i) :
    relDrIso f hf j (δ (pullGlobalCx f hf) e x) =
      δH ℂ f e (drIso D i x) := by
  symm
  rw [eq_relDrIso_iff, δH_apply, relRestrictSmooth, relIntegration,
    ← naturality, ← naturality, restrictSmooth_drIso]

end Form

theorem IntegralClassDetects.assemblyStep [DrCmp] : IntegralClassDetects := by
  intro X _ _ _ _ i α deg h e
  rw [← cls_eq_zero' deg h]
  apply (DrCmp.qiso X i).1
  rw [map_zero, integration_cls _ h, e]

end Analytic
end OAI.NumberTheory.Transcendence
