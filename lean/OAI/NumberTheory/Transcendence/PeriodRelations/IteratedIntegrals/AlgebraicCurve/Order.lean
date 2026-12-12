module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.LinearSystems
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.BasicMaps
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Orders

Agreement by semipositivity comparison and approximation.
Application also to Weierstrass points.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve

open Curve
open AlgebraicGeometry CategoryTheory

variable {X Y : Curve}

lemma closed_iff (X : Curve) (b : X.X.X) :
    IsClosed ({b} : Set X.X.X) ↔ Order.coheight b = 1 := by
  have h : 1 = Order.height b + Order.coheight b := by
    simpa [X.good.dim] using X.X.π.rdim_eq b
  have h0 : IsClosed ({b} : Set X.X.X) ↔ IsMin b := by
    constructor
    · intro hc c hcb
      have sp : b ⤳ c := hcb
      have : c = b := sp.mem_closed hc rfl
      exact this.ge
    · intro m
      refine isClosed_of_closure_subset fun c hc => ?_
      have le : c ≤ b := specializes_iff_mem_closure.mpr hc
      exact (Specializes.antisymm (x := c) (y := b) (m le) le).eq
  rw [h0, ← Order.height_eq_zero]
  constructor
  · intro hh; simpa [hh] using h.symm
  · intro hc; rw [hc] at h; simpa using h.symm

lemma coheight_base (x : X.P) : Order.coheight (base x) = 1 :=
  (closed_iff ..).mp (SFT.ratPt_closed x)

lemma dvr (x : X.P) :
    IsDiscreteValuationRing (X.X.X.presheaf.stalk (base x)) := by
  have nf : ¬ IsField (X.X.X.presheaf.stalk (base x)) := by
    intro h
    have := ringKrullDim_eq_zero_of_isField h
    rw [ringKrullDim_stalk_eq_coheight, coheight_base] at this
    simp at this
  have : SmoothOfRelativeDimension 1 X.X.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance,X.good.dim⟩
  have := (X.X.π.smoothAt (base x)).isDomain
  exact ((IsDiscreteValuationRing.TFAE _ nf).out 2 1).mp
    (GoodCurve.valuation_stalk X.X.π (base x))

lemma parameter (x : X.P) : ∃ t : X.Fr, t ≠ 0 ∧ order x t = 1 := by
  have := dvr x
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible
    (X.X.X.presheaf.stalk (base x))
  let t := incK (base x) s
  have hn : t ≠ 0 := (map_ne_zero_iff _ (incK_injective _)).mpr hs.ne_zero
  exact ⟨t, hn, (Scheme.ord_eq_iff (coheight_base x) hn).mpr
    (Ring.ordFrac_irreducible hs)⟩

lemma order_nonneg [Points] {x : X.P} {t : X.Fr} (ht : t ≠ 0) (h : 0 ≤ divf t x) :
    0 ≤ order x t := by
  obtain ⟨s,rfl,_⟩ := (pen_pt_aff_iff ..).mp (pen_pt h)
  have hs : (s : (X.X.X.presheaf.stalk (base x))) ≠ 0 := ne_zero_of_map ht
  have := dvr x
  exact (Scheme.le_ord_iff (coheight_base x) ht).mpr
    (Ring.ordFrac_ge_one_of_ne_zero hs)

private lemma compare_orders {A : Type} [AddCommGroup A] (v w : A →+ ℤ)
    (h : ∀ a, 0 ≤ v a → 0 ≤ w a) (hv : ∃ a, v a = 1) (hw : ∃ a, w a = 1) (a : A) :
    w a = v a := by
  obtain ⟨s, hs⟩ := hv
  have le {a b} (hle : v a ≤ v b) : w a ≤ w b :=
    sub_nonneg.mp (by simpa using h (b-a) (by simpa using hle))
  have eq {a b} (he : v a = v b) : w a = w b := (le he.le).antisymm (le he.ge)
  have slope (b : A) : w b = v b * w s := by
    simpa using (eq (b := v b • s) (a := b) (by simp [hs]))
  obtain ⟨t,ht⟩ := hw
  have one : w s = 1 := by
    have hn := h s (by omega)
    have hd : w s ∣ 1 := ht ▸ (slope t).symm ▸ dvd_mul_left _ _
    rw [← isUnit_iff_dvd_one, Int.isUnit_iff] at hd
    omega
  rw [slope a,one,mul_one]

lemma order_eq [RiemannRoch] (x : X.P) (t : X.Fr) : order x t = divf t x := by
  by_cases ht : t = 0
  · subst t
    rw [divf_zero,Finsupp.zero_apply]
    exact congrFun Scheme.ord_zero _
  let w : Additive X.Frˣ →+ ℤ :=
    { toFun := fun f => order x f.toMul
      map_add' := fun a b => Scheme.ord_mul a.toMul.ne_zero b.toMul.ne_zero
      map_zero' := (Scheme.ord_eq_iff (coheight_base x) one_ne_zero).mpr (map_one _) }
  let v : Additive X.Frˣ →+ ℤ :=
    { toFun := fun f => divf (f.toMul.val) x
      map_add' := fun a b =>
        DFunLike.congr_fun (divf_mul a.toMul.ne_zero b.toMul.ne_zero) x
      map_zero' := DFunLike.congr_fun divf_one x }
  refine compare_orders v w (fun a => order_nonneg a.toMul.ne_zero) ?_ ?_
    (.ofMul (Units.mk0 t ht))
  · obtain ⟨s,hs,hs1⟩ := approx_divf {x} (fun _ => 1)
    exact ⟨.ofMul (Units.mk0 s hs),hs1 x (by simp)⟩
  · obtain ⟨s,hs,hs1⟩ := parameter x
    exact ⟨.ofMul (Units.mk0 s hs),hs1⟩
/-! ## Pullbacks of rational functions -/

open Scheme.pt

lemma eta_support (X : Curve) : X.etaPt.support = genericPoint X.X.X :=
  support_ptOs _

lemma pen_etaPt (t : X.Fr) :
    (pen t).hom.pt X.etaPt = ProjectiveLine.mkPt 0 X.etaBase t :=
  congrArg Subtype.val (pen_eta t)

section

variable {K : Type} [Field K]

lemma eq_etaPt_map (x : X.X.X.pt K) (hx : x.support = genericPoint X.X.X) :
    ∃ ι : X.Fr →+* K, x = X.etaPt.map ι := by
  have : ∃ ι : X.X.X.Os x.support →+* K, x = (X.X.X.ptOs x.support).map ι :=
    ⟨_, x.ptOs_map_evalOs.symm⟩
  rw [hx] at this
  exact this

private lemma pen_eta_map (t : X.Fr) (ι : X.Fr →+* K) :
    (pen t).hom.pt (X.etaPt.map ι) = (P1.mk (X.etaBase.map ι) 0 (ι t)).val := by
  rw [pt_map, pen_etaPt]
  exact ProjectiveLine.mkPt_map ..

lemma etaPt_map_injective :
    Function.Injective (fun ι : X.Fr →+* K => X.etaPt.map ι) := by
  intro i j hij
  have hb : X.etaBase.map i = X.etaBase.map j := by
    simpa only [etaBase, pt_map] using congrArg X.X.π.pt hij
  ext t
  have h := congrArg (pen t).hom.pt hij
  rw [pen_eta_map, pen_eta_map, hb] at h
  exact P1.mk_injective (X.etaBase.map j) 0 (Subtype.ext h)

end

section
variable {p : X.X ⟶ Y.X} {ι : Y.Fr →+* X.Fr}

lemma Pull.base_map (hi : Pull p ι) : Y.etaBase.map ι = X.etaBase := by
  unfold etaBase
  rw [← pt_map, ← hi, ← pt_comp, p.over]

variable [Points]

lemma exists_pull (hp : Nonconstant p) : ∃! ι, Pull p ι := by
  have d : DenseRange p.hom := Y.X.denseRange_ratPt.mono (by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hp.surjective y
    exact ⟨_, (support_pt p.hom x.val).symm⟩)
  have gen : (p.hom.pt X.etaPt).support = genericPoint Y.X.X := by
    rw [support_pt, eta_support]
    have h := (genericPoint_spec X.X.X).image p.hom.continuous
    rw [Set.image_univ, d.closure_range] at h
    exact h.eq (genericPoint_spec _)
  obtain ⟨i,hi⟩ := eq_etaPt_map _ gen
  exact ⟨i, hi, fun j hj => etaPt_map_injective (hj.symm.trans hi)⟩

lemma Pull.eq (hi : Pull p ι) (hp : Nonconstant p) (t : Y.Fr) : ι t = hp.pull t := by
  have h : (pen (hp.pull t)).hom.pt X.etaPt =
      (pen t).hom.pt (Y.etaPt.map ι) := by
    rw [hp.pen_pull, ← hi]; rfl
  rw [pen_etaPt, pen_eta_map, hi.base_map] at h
  exact P1.mk_injective X.etaBase 0 (Subtype.ext h.symm)

end

lemma Pull.order_mul [RiemannRoch] {p : X.X ⟶ Y.X} {ι : Y.Fr →+* X.Fr}
    (hi : Pull p ι) (hp : Nonconstant p) (x : X.P) (t : Y.Fr) :
    order x (ι t) = Curve.mult p.pt (X.atC x) * order (p.pt x) t := by
  rw [hi.eq hp, order_eq, order_eq]
  exact divf_pull hp t x

/-! ## Weierstrass points -/

lemma mult_of_single_fiber [Points] {p : X.X ⟶ Y.X}
    (hp : Nonconstant p) (y : Y.P) (x : X.P)
    (h : ∀ z, p.pt z = y ↔ z = x) :
    Curve.mult p.pt (X.atC x) = Curve.degree p.pt := by
  have s : (hp.finite_fiber y).toFinset = {x} := by
    ext z
    simpa using h z
  simpa only [s, Finset.sum_singleton] using hp.sum_mult y

lemma nonconstant_of_degree_pos [Points] (S : SurfaceDictionary) {p : X.X ⟶ Y.X}
    (d : 0 < Curve.degree p.pt) : Nonconstant p := by
  rw [nonconstant_iff_complex]
  by_contra! h
  obtain ⟨x⟩ := (inferInstance : Nonempty X.P)
  have e : (p.pt : X.C → Y.C) = fun _ => p.pt (X.atC x) :=
    funext fun _ => h _ _
  rw [e, S.degree_const] at d
  omega

section
variable [RiemannRoch]

private lemma pole_of_weier (S : SurfaceDictionary) (genus : P1.curve.genus = 0)
    (hg : 2 ≤ X.genus) (hh : X.Hyper) (x : X.P) (hx : X.mate x = x) :
    ∃ t : X.Fr, t ≠ 0 ∧ -(X.genus : ℤ) ≤ order x t ∧
      order x t < 0 ∧ ∀ y ≠ x, 0 ≤ order y t := by
  obtain ⟨p,d⟩ := (S.hyper X hg).mp hh
  have hp := nonconstant_of_degree_pos S (by omega : 0 < Curve.degree p.pt)
  have fiber (z : X.P) : p.pt z = p.pt x ↔ z = x := by
    rw [eq_comm, ← P1.curve.atC_injective.eq_iff, ← pt_atC, ← pt_atC,
      (S.deck X hg _ (holAt_pt _) d).2.1, pt_atC]
    rw [show X.iota.hom.pt x = _ from hx, or_self, X.atC_injective.eq_iff]
  obtain ⟨u,hu,ne,zero⟩ := exists_avoid_high
    (D := Finsupp.single (p.pt x) 1) (by simp [genus]) {p.pt x}
  have ux : divf u (p.pt x) = -1 :=
    eq_neg_of_add_eq_zero_left (by simpa using zero _ (Finset.mem_singleton_self _))
  have m := mult_of_single_fiber hp _ x fiber
  have val : order x (hp.pull u) = -2 := by
    rw [order_eq, divf_pull, ux, m, d]
    norm_num
  refine ⟨_, (map_ne_zero hp.pull).mpr ne, by omega, by omega, fun y hy => ?_⟩
  have hi := ((mem_systemD.mp hu).resolve_left ne) (p.pt y)
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (mt (fiber y).mp hy), add_zero] at hi
  rw [order_eq, divf_pull]
  exact mul_nonneg (by positivity) hi

private lemma weier_of_pole (S : SurfaceDictionary)
    (hg : 2 ≤ X.genus) (hh : X.Hyper) (x : X.P)
    (t : X.Fr) (lb : -(X.genus : ℤ) ≤ order x t)
    (lt : order x t < 0) (h : ∀ y ≠ x, 0 ≤ order y t) :
    X.mate x = x := by
  simp_rw [order_eq] at lb lt h
  have pole := divf_neg_iff.mp lt
  have nc : Nonconstant (pen t) := by
    by_contra e
    obtain ⟨a,rfl⟩ := (not_nonconstant_pen _).mp e
    simp at lt
  unfold Curve.mate
  rw [← X.atC_injective.eq_iff, ← pt_atC, S.weier X hg hh _ (P1.curve.atC P1.ptInfty)]
  refine ⟨_, holAt_pt (pen t), (S.nonconstant _).mp nc, ?_, fun z => ⟨?_, ?_⟩⟩
  · have ne : P1.ptInfty ≠ P1.pt0 := (P1.aff_ne_ptInfty 0).symm
    rw [divf,Finsupp.sub_apply,nc.fiberD_apply,nc.fiberD_apply,pole,ite_eq_right ne,ite_eq_left rfl] at lb
    omega
  · intro hz
    obtain ⟨y,rfl⟩ := nc.algebraic hz
    rw [pt_atC, P1.curve.atC_injective.eq_iff] at hz
    exact congrArg _ (by_contra fun hy => (divf_neg_iff.mpr hz).not_ge (h y hy))
  · rintro rfl; rw [pt_atC,pole]

end

theorem LocalDictionary.of_hypotheses [RiemannRoch] [Geometry]
    (S : SurfaceDictionary) : LocalDictionary where
  bij X := by
    refine ⟨fun x _ => coheight_base x, X.X.support_injective.injOn,
      fun b h => ?_⟩
    obtain ⟨x,hx⟩ := SFT.exists_ratPt ((closed_iff X b).mpr h)
    exact ⟨x,trivial,hx⟩
  closed := closed_iff
  dvr := AlgebraicCurve.dvr
  parameter := AlgebraicCurve.parameter
  ord := order_eq
  pull := exists_pull
  mult hp := fun {_} hi => Pull.order_mul hi hp
  weier hg hh x := ⟨pole_of_weier S genus_P1 hg hh x,
    by rintro ⟨t,_,a,b,c⟩; exact weier_of_pole S hg hh x t a b c⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve
