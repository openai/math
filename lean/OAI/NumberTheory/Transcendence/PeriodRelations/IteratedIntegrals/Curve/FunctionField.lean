module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.BranchedMaps
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.ProjectiveLine
public import Mathlib.AlgebraicGeometry.FunctionField
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import Mathlib.AlgebraicGeometry.SpreadingOut
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension

/-!
# Function field

Rational functions and maps to the projective line.
For curve geometry (Paper 5); also used in connection with Dwork
hypersurfaces (e.g., Belyi case of Abel calculation).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Filter

variable (X : Curve)

lemma connected : ConnectedSpace X.X.X :=
  (X.X.connected_complex_pt_iff MixedTate.qfiber).mp inferInstance

instance : IsIntegral X.X.X :=
  have := X.connected
  X.X.π.isIntegral_of_smooth

/-- Function field. -/
def Fr : Type := X.X.X.functionField
instance : Field X.Fr := by unfold Fr; infer_instance

/-- The generic point, as a point over the function field. -/
def etaPt : X.X.X.pt X.Fr :=
  ⟨X.X.X.fromSpecStalk (genericPoint X.X.X)⟩

def etaBase : (Sp qbar).pt X.Fr :=
  X.X.π.pt X.etaPt

instance : Algebra qbar X.Fr := X.etaBase.toRingHom.toAlgebra

def eta : X.X.pt X.etaBase := ⟨X.etaPt,rfl⟩

variable {X}

lemma hom_ext_eta {Y : SchFT qbar} {f g : X.X ⟶ Y}
    (h : f.pt X.eta = g.pt X.eta) : f = g := by
  let i := X.X.X.fromSpecStalk (genericPoint X.X.X)
  have : IsDominant i := by
    constructor
    rintro x
    refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      ((genericPoint_spec X.X.X).specializes (y := x) trivial).mem_closure
    exact ⟨_,Scheme.fromSpecStalk_closedPoint⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  exact SFT.Hom.ext (IsSchemeTheoreticallyDominant.ext Y.π (f.over.trans g.over.symm)
    i (congrArg (·.val.hom) h))

lemma exists_pt_eta {Y : SchFT qbar} [IsProper Y.π]
    (y : Y.pt X.etaBase) : ∃ f : X.X ⟶ Y, f.pt X.eta = y := by
  obtain ⟨U,hU,g,e,c⟩ := spread_out_of_isGermInjective' X.X.π Y.π
    (x := genericPoint _) y.val.hom (congrArg (·.hom) y.property)
  have := X.connected
  have : SmoothOfRelativeDimension 1 X.X.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance,X.good.dim⟩
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_,hU⟩⟩
  obtain ⟨f,rfl,hf⟩ := GoodCurve.extend X.X.π Y.π U.ι g c
  rw [Scheme.Opens.fromSpecStalkOfMem_ι_assoc] at e
  exact ⟨⟨f,hf⟩,Subtype.ext (Scheme.pt.ext e.symm)⟩

lemma exists_pen (f : X.Fr) :
    ∃ p : X.X ⟶ P1.curve.X, p.pt X.eta = P1.mk _ 0 f := by
  have : IsProper P1.curve.X.π := IsProjective.isProper _
  exact exists_pt_eta _

/-- Morphism given by a rational function. -/
def pen (f : X.Fr) : X.X ⟶ P1.curve.X := Classical.choose (exists_pen f)

lemma pen_eta (f : X.Fr) :
    (pen f).pt X.eta = P1.mk _ 0 f :=
  Classical.choose_spec (exists_pen f)

lemma pen_injective : Function.Injective (pen (X := X)) := by
  intro f g h
  apply P1.mk_injective X.etaBase 0
  rw [← pen_eta, ← pen_eta, h]

@[simp]
lemma pen_algebraMap (z : qbar) :
    pen (algebraMap qbar X.Fr z) = X.constPt (P1.aff z) := by
  apply hom_ext_eta
  rw [pen_eta, constPt, SFT.pt_comp, SFT.ratEquiv_pt, P1.aff, P1.ratMap_mk]
  rfl

private lemma infty_eta :
    (X.constPt P1.ptInfty).pt X.eta = P1.mk _ 1 0 := by
  rw [constPt, SFT.pt_comp, SFT.ratEquiv_pt, P1.ptInfty, P1.ratMap_mk, map_zero]

lemma pen_ne_infty (f : X.Fr) : pen f ≠ X.constPt P1.ptInfty := by
  intro h
  apply P1.mk_ne_zero X.etaBase zero_ne_one f
  rw [← pen_eta, h, infty_eta]

lemma mem_range_pen (p : X.X ⟶ P1.curve.X) :
    p ∈ Set.range pen ↔ p ≠ X.constPt P1.ptInfty := by
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨f,rfl⟩; exact pen_ne_infty f
  · have h : p.pt X.eta ≠ P1.mk _ 1 0 := fun e => hp (hom_ext_eta (e.trans infty_eta.symm))
    obtain ⟨f,hf⟩ := (P1.mem_range_mk_iff _ zero_ne_one _).mpr h
    exact ⟨f,hom_ext_eta ((pen_eta f).trans hf)⟩

lemma Nonconstant.mem_range_pen {p : X.X ⟶ P1.curve.X} (hp : Nonconstant p) :
    p ∈ Set.range pen :=
  (Curve.mem_range_pen p).mpr fun e => hp ⟨_,e⟩

@[simp]
lemma pen_zero : pen (0 : X.Fr) = X.constPt P1.pt0 := by
  simpa only [map_zero,P1.pt0] using (pen_algebraMap (X := X) 0)

@[simp]
lemma pen_one : pen (1 : X.Fr) = X.constPt (P1.aff 1) := by
  simpa only [map_one] using (pen_algebraMap (X := X) 1)

lemma not_nonconstant_pen (f : X.Fr) :
    ¬ Nonconstant (pen f) ↔ f ∈ Set.range (algebraMap qbar X.Fr) := by
  rw [Nonconstant, not_not]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨p,rfl⟩ := P1.curve.X.ratEquiv.surjective p
    change pen f = X.constPt p at hp
    have h : p ≠ P1.ptInfty := by
      rintro rfl
      exact pen_ne_infty f hp
    obtain ⟨z,rfl⟩ := (P1.mem_range_aff_iff p).mpr h
    exact ⟨z,pen_injective ((pen_algebraMap z).trans hp.symm)⟩
  · rintro ⟨z,rfl⟩; exact ⟨_,pen_algebraMap z⟩

lemma Nonconstant.ne_zero {f : X.Fr} (hf : Nonconstant (pen f)) : f ≠ 0 := by
  rintro rfl; exact hf ⟨_,pen_zero⟩

/-! ## Specialization -/

/-- Inclusion of the local ring into the function field. -/
def incK (x : X.X.X) : X.X.X.Os x →+* X.Fr :=
  algebraMap (X.X.X.presheaf.stalk x) X.X.X.functionField

lemma incK_injective (x : X.X.X) : Function.Injective (incK x) :=
  IsFractionRing.injective (X.X.X.presheaf.stalk x) X.X.X.functionField

section

variable {L : Type} [Field L] {s : (Sp qbar).pt L}

private lemma simultaneous (f : X.Fr) (x : X.X.pt s) :
    ∃ i t, P1.mk X.etaBase 0 f = P1.mk _ i (incK x.val.support t) ∧
      (pen f).pt x = P1.mk _ i (x.val.evalOs t) := by
  let y := X.X.X.ptOs x.val.support
  obtain ⟨i,t,e⟩ := P1.exists_mk _ ((pen f).pt ⟨y,rfl⟩)
  replace e := congrArg Subtype.val e
  change (pen f).hom.pt y = ProjectiveLine.mkPt i (X.X.π.pt y) t at e
  refine ⟨i,t,?_,?_⟩
  · rw [← pen_eta]
    have h : y.map (incK _) = X.etaPt :=
      Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
        ((genericPoint_spec _).specializes trivial))
    replace e := congrArg (·.map (incK _)) e
    replace e := e.trans (ProjectiveLine.mkPt_map ..)
    rw [← Scheme.pt.pt_map,
      ← Scheme.pt.pt_map, h] at e
    exact Subtype.ext e
  · replace e := congrArg (·.map x.val.evalOs) e
    have h : y.map x.val.evalOs = x.val := x.val.ptOs_map_evalOs
    replace e := e.trans (ProjectiveLine.mkPt_map ..)
    rw [← Scheme.pt.pt_map,
      ← Scheme.pt.pt_map, h, x.property] at e
    exact Subtype.ext e

lemma pen_pt_incK (x : X.X.pt s) (u : X.X.X.Os x.val.support) :
    (pen (incK _ u)).pt x = P1.mk _ 0 (x.val.evalOs u) := by
  obtain ⟨i,t,g,r⟩ := simultaneous (incK _ u) x
  rw [r]
  by_cases hi : i = 0
  · subst i
    rw [incK_injective _ (P1.mk_injective _ _ g)]
  · rw [P1.mk_eq_iff _ (Ne.symm hi), ← map_mul] at g
    have h : u * t = 1 := incK_injective _ (g.trans (map_one _).symm)
    symm
    rw [P1.mk_eq_iff _ (Ne.symm hi), ← map_mul, h, map_one]

lemma pen_pt_aff_iff (x : X.X.pt s) (f : X.Fr) (z : L) :
    (pen f).pt x = P1.mk _ 0 z ↔
      ∃ t, incK x.val.support t = f ∧ x.val.evalOs t = z := by
  constructor
  · intro h
    obtain ⟨i,t,g,r⟩ := simultaneous f x
    rw [h] at r
    by_cases hi : i = 0
    · subst i
      exact ⟨t,P1.mk_injective _ _ g.symm,P1.mk_injective _ _ r.symm⟩
    · rw [P1.mk_eq_iff _ (Ne.symm hi)] at g r
      obtain ⟨u,hu⟩ := ((isUnit_map_iff x.val.evalOs t).mp
        (.of_mul_eq_one_right _ r)).exists_left_inv
      rw [mul_comm] at g r
      exact ⟨u,left_inv_eq_right_inv (by rw [← map_mul, hu, map_one]) g,
        left_inv_eq_right_inv (by rw [← map_mul, hu, map_one]) r⟩
  · rintro ⟨t,rfl,rfl⟩; exact pen_pt_incK x t

variable {x : X.X.pt s} {f g : X.Fr} {a b : L}

lemma pen_add (hf : (pen f).pt x = P1.mk _ 0 a) (hg : (pen g).pt x = P1.mk _ 0 b) :
    (pen (f + g)).pt x = P1.mk _ 0 (a + b) := by
  obtain ⟨_,rfl,rfl⟩ := (pen_pt_aff_iff ..).mp hf
  obtain ⟨_,rfl,rfl⟩ := (pen_pt_aff_iff ..).mp hg
  rw [← map_add, ← map_add, pen_pt_incK]

lemma pen_mul (hf : (pen f).pt x = P1.mk _ 0 a) (hg : (pen g).pt x = P1.mk _ 0 b) :
    (pen (f * g)).pt x = P1.mk _ 0 (a * b) := by
  obtain ⟨_,rfl,rfl⟩ := (pen_pt_aff_iff ..).mp hf
  obtain ⟨_,rfl,rfl⟩ := (pen_pt_aff_iff ..).mp hg
  rw [← map_mul, ← map_mul, pen_pt_incK]

lemma pen_sub (hf : (pen f).pt x = P1.mk _ 0 a) (hg : (pen g).pt x = P1.mk _ 0 b) :
    (pen (f - g)).pt x = P1.mk _ 0 (a - b) := by
  obtain ⟨_,rfl,rfl⟩ := (pen_pt_aff_iff ..).mp hf
  obtain ⟨_,rfl,rfl⟩ := (pen_pt_aff_iff ..).mp hg
  rw [← map_sub, ← map_sub, pen_pt_incK]

end

/-! ## Identities from cofinite values -/

section
variable [Points]

lemma hom_ext_infinite {Y : Curve} {f g : X.X ⟶ Y.X}
    (h : Set.Infinite {x : X.P | f.pt x = g.pt x}) : f = g := by
  apply hom_ext_complex
  suffices (f.pt : X.C → Y.C) = g.pt from congrFun this
  by_contra hn
  refine h (((finite_equalizer (holAt_pt f) (holAt_pt g) hn).preimage
    X.atC_injective.injOn).subset ?_)
  intro x (hx : f.pt x = g.pt x)
  change f.pt (X.atC x) = g.pt (X.atC x)
  rw [pt_atC, pt_atC, hx]

lemma hom_ext_cofinite {Y : Curve} {f g : X.X ⟶ Y.X}
    (h : ∀ᶠ x : X.P in cofinite, f.pt x = g.pt x) : f = g :=
  hom_ext_infinite ((frequently_cofinite_iff_infinite ..).mp h.frequently)

lemma eventually_ne {Y : Curve} {f g : X.X ⟶ Y.X} (hne : f ≠ g) :
    ∀ᶠ x : X.P in cofinite, f.pt x ≠ g.pt x := by
  by_contra! h
  exact hne (hom_ext_infinite ((frequently_cofinite_iff_infinite ..).mp h))

lemma eventually_pen_ne_infty (f : X.Fr) :
    ∀ᶠ x : X.P in cofinite, (pen f).pt x ≠ P1.ptInfty := by
  simpa only [constPt_pt] using eventually_ne (pen_ne_infty f)

end

/-! ## Evaluation -/

open Classical in
/-- Value at regular points; extended by zero at poles. -/
def evalf (f : X.Fr) (x : X.P) : qbar :=
  if h : (pen f).pt x ≠ P1.ptInfty then
    ((P1.mem_range_aff_iff _).mpr h).choose else 0

variable {f g : X.Fr} {x : X.P}

lemma pen_evalf (h : (pen f).pt x ≠ P1.ptInfty) :
    (pen f).pt x = P1.aff (evalf f x) := by
  rw [evalf, dite_eq_left h]
  exact ((P1.mem_range_aff_iff _).mpr h).choose_spec.symm

lemma evalf_eq {z : qbar} (h : (pen f).pt x = P1.aff z) :
    evalf f x = z :=
  P1.aff_injective ((pen_evalf (h ▸ P1.aff_ne_ptInfty z)).symm.trans h)

lemma evalf_of_pole (h : (pen f).pt x = P1.ptInfty) : evalf f x = 0 := by simp [evalf,h]

@[simp] lemma evalf_algebraMap (z : qbar) (x : X.P) :
    evalf (algebraMap qbar X.Fr z) x = z :=
  evalf_eq (by rw [pen_algebraMap, constPt_pt])

@[simp] lemma evalf_zero (x : X.P) : evalf 0 x = 0 := by
  simpa only [map_zero] using evalf_algebraMap 0 x

@[simp] lemma evalf_one (x : X.P) : evalf 1 x = 1 := by
  simpa only [map_one] using evalf_algebraMap 1 x

section
variable [Points]

lemma eventually_pen_evalf (f : X.Fr) :
    ∀ᶠ x : X.P in cofinite, (pen f).pt x = P1.aff (evalf f x) :=
  (eventually_pen_ne_infty f).mono fun _ => pen_evalf

lemma eventually_evalf_ne (hne : f ≠ g) :
    ∀ᶠ x : X.P in cofinite, evalf f x ≠ evalf g x := by
  filter_upwards [eventually_pen_evalf f, eventually_pen_evalf g,
    eventually_ne (pen_injective.ne hne)] with x hf hg h e
  exact h (by rw [hf,hg,e])

lemma eventually_evalf_ne_zero (hne : f ≠ 0) :
    ∀ᶠ x : X.P in cofinite, evalf f x ≠ 0 := by
  simpa only [evalf_zero] using eventually_evalf_ne hne

lemma evalf_ext (h : ∀ᶠ x in cofinite, evalf f x = evalf g x) : f = g := by
  by_contra hn
  obtain ⟨_,e,ne⟩ := (h.and (eventually_evalf_ne hn)).exists
  exact ne e

lemma eventually_evalf_add (f g : X.Fr) :
    ∀ᶠ x in cofinite, evalf (f + g) x = evalf f x + evalf g x := by
  filter_upwards [eventually_pen_evalf f, eventually_pen_evalf g] with _ hf hg
  exact evalf_eq (pen_add hf hg)

lemma eventually_evalf_mul (f g : X.Fr) :
    ∀ᶠ x in cofinite, evalf (f * g) x = evalf f x * evalf g x := by
  filter_upwards [eventually_pen_evalf f, eventually_pen_evalf g] with _ hf hg
  exact evalf_eq (pen_mul hf hg)

/-! ## Pullback -/

namespace Nonconstant

variable {Y Z : Curve} {p : X.X ⟶ Y.X}

lemma tendsto_cofinite (hp : Nonconstant p) :
    Tendsto (p.pt : X.P → Y.P) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => hp.finite_fiber _)

lemma comp {q : Y.X ⟶ Z.X} (hp : Nonconstant p) (hq : Nonconstant q) :
    Nonconstant (p ≫ q) := by
  rw [nonconstant_iff]
  obtain ⟨z,z',hne⟩ := exists_pair_ne Z.P
  obtain ⟨y,rfl⟩ := hq.surjective z
  obtain ⟨y',rfl⟩ := hq.surjective z'
  obtain ⟨x,rfl⟩ := hp.surjective y
  obtain ⟨x',rfl⟩ := hp.surjective y'
  exact ⟨x,x',by simpa only [SFT.pt_comp]⟩

lemma exists_pull (hp : Nonconstant p) :
    ∃ k : Y.Fr →ₐ[qbar] X.Fr, ∀ u, pen (k u) = p ≫ pen u := by
  have H (u : Y.Fr) : p ≫ pen u ∈ Set.range pen := by
    apply (Curve.mem_range_pen _).mpr
    intro e
    apply pen_ne_infty u
    refine hom_ext fun y => ?_
    obtain ⟨x,rfl⟩ := hp.surjective y
    rw [← SFT.pt_comp,e,constPt_pt,constPt_pt]
  choose k hk using H
  have hc (z : qbar) : k (algebraMap qbar Y.Fr z) = algebraMap qbar X.Fr z := by
    apply pen_injective
    refine hom_ext fun x => ?_
    rw [hk,SFT.pt_comp,pen_algebraMap,pen_algebraMap,constPt_pt,constPt_pt]
  have ev (u : Y.Fr) : ∀ᶠ x in cofinite, evalf (k u) x = evalf u (p.pt x) := by
    filter_upwards [hp.tendsto_cofinite.eventually (eventually_pen_evalf u)] with x hx
    exact evalf_eq (by rw [hk,SFT.pt_comp]; exact hx)
  refine ⟨{ toFun := k
            commutes' := hc
            map_zero' := by simpa only [map_zero] using hc 0
            map_one' := by simpa only [map_one] using hc 1
            map_add' := ?_
            map_mul' := ?_ }, hk⟩
  · intro u v
    apply evalf_ext
    filter_upwards [ev (u * v), ev u, ev v, eventually_evalf_mul (k u) (k v),
      hp.tendsto_cofinite.eventually (eventually_evalf_mul u v)] with x e a b r s
    rw [e,r,a,b]
    exact s
  · intro u v
    apply evalf_ext
    filter_upwards [ev (u + v), ev u, ev v, eventually_evalf_add (k u) (k v),
      hp.tendsto_cofinite.eventually (eventually_evalf_add u v)] with x e a b r s
    rw [e,r,a,b]
    exact s

/-- Pullback of rational functions, characterized by the identity on pencils. -/
def pull (hp : Nonconstant p) : Y.Fr →ₐ[qbar] X.Fr :=
  hp.exists_pull.choose

lemma pen_pull (hp : Nonconstant p) (u : Y.Fr) :
    pen (hp.pull u) = p ≫ pen u :=
  hp.exists_pull.choose_spec u

@[simp] lemma evalf_pull (hp : Nonconstant p) (u : Y.Fr) (x : X.P) :
    evalf (hp.pull u) x = evalf u (p.pt x) := by
  by_cases h : (pen u).pt (p.pt x) = P1.ptInfty
  · rw [evalf_of_pole h]
    exact evalf_of_pole (by rw [pen_pull, SFT.pt_comp, h])
  · exact evalf_eq (by rw [pen_pull, SFT.pt_comp, pen_evalf h])

lemma pull_comp {q : Y.X ⟶ Z.X} (hp : Nonconstant p) (hq : Nonconstant q) (u : Z.Fr) :
    (hp.comp hq).pull u = hp.pull (hq.pull u) := by
  apply pen_injective
  rw [pen_pull,pen_pull,pen_pull,Category.assoc]

@[simp] lemma pull_id (h : Nonconstant (𝟙 X.X)) (f : X.Fr) :
    h.pull f = f :=
  pen_injective ((h.pen_pull f).trans (Category.id_comp _))

end Nonconstant
end

open Analytic

/-- Algebraization plus descent node. -/
class Descends : Prop where
  descend_of_infinite {X Y : Curve} {f : X.C → Y.C} (hf : ∀ x, HolAt f x)
      (halg : Set.Infinite {x : X.P | f (X.atC x) ∈ Set.range Y.atC}) :
    ∃ p : X.X ⟶ Y.X, p.pt = f

export Descends (descend_of_infinite)

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
