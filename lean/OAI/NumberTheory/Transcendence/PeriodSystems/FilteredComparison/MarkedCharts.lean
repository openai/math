module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison.FiberCoefficients
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Horizontality
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin.Coordinates
import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.IteratedPeriods.FlatBettiFrames
import OAI.Analysis.MultivariableLinearODE
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix

/-!
# Period matrices on marked coordinate charts

A horizontal Betti basis pulls back along the augmentation. Multiplying the
de Rham coordinate matrix by the inverse comparison matrix gives the periods
in this Betti basis.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

open _root_.AlgebraicGeometry CategoryTheory Module
open PeriodRelations PeriodRelations.Marked PeriodRelations.LogCharts IteratedPeriods LogRecipe
open GaussManin PeriodRelations.Adelic.Relative.GenericFiber Cell Matrix

variable {W : MarkedBase} {n : Type} {E : MarkedPairFamily W n}
  {K : IntermediateField ℚ ℂ} {P : AffineProbe W K}
  {A k : Type} [CommRing A] [Field k]
  {q : Sp A ⟶ W.model.X}
  [Algebra k A] [Algebra k ℂ]
  {ι : Type} [Fintype ι] {t : ι → A} {a : ι → Axis A} {c : CoordinatePatch k t}

section Marks
variable {Z : Cell (SchFT A)} (v : ChartFactorization P q) (T : Augmentation E q Z)

/-- A Betti marking on a coordinate patch. -/
public structure MarkedChart (c : CoordinatePatch k t) where
  view : C(c.s, P.LiftedPoint)
  pin (z : c.s) : (c.p z).toRingHom.comp v.r = (P.pointOverOfLift (view z)).hom
  pt (z : c.s) : q.pt (c.probe z) = (W.coveringPoint (P.lift (view z))).val
  sections (j : n) :
    ∃ b, ∀ z, Z.evB ℚ E.degree c.probe z rfl b =
      T.a.pullB ℚ E.degree (pt z) (E.bettiBasis (P.lift (view z)) j)

/-- Every point admits a marked coordinate patch over compatible embeddings. -/
public lemma marked [Algebra.Smooth k A] (h : E.HasLocalBettiBasis)
    (κ : K →+* k) (sq : v.Over κ) (align : (algebraMap k ℂ).comp κ = algebraMap K ℂ)
    (ax : AxisCoordinates k A t a) (x : A →ₐ[k] ℂ) :
    ∃ (c : CoordinatePatch k t) (z : c.s), c.p z = x ∧ Nonempty (MarkedChart v T c) := by
  have sm : Smooth (Sp.map (algebraMap K P.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : IsSFT (Sp.map (algebraMap K P.A)) := {}
  let V : SmoothBaseChange W := {
    field := K
    embedding := algebraMap K ℂ
    coefficients := fieldInclusion P.le
    square := rfl
    source := ⟨_, Sp.map (algebraMap K P.A)⟩
    smooth := sm
    hom := P.f
    «over» := P.over }
  obtain ⟨c, z, hx, -⟩ := covering ax x
  let p : C(c.s, P.Points) := {
    toFun y := ⟨(c.p y).toRingHom.comp v.r, fun r => by
      change c.p y ((v.r.comp _) r) = _
      rw [show _ = _ from sq]
      exact ((c.p y).commutes _).trans (DFunLike.congr_fun align r)⟩
    continuous_toFun := (Sol.continuous_iff _).mpr
      (fun r => (c.hol (v.r r)).continuousOn.domRestrict) }
  let f : C(c.s, V.Points) := ⟨_, (Sol.ptHomeo _ _).continuous.comp p.continuous⟩
  obtain ⟨d, hd⟩ := W.surj (V.pointsMap (f z))
  obtain ⟨U, hz, op, b, e, -, secs⟩ := h.lift V _ d hd
  obtain ⟨S, os, eq⟩ := isOpen_induced_iff.mp (op.preimage f.continuous)
  let c' := c.shrink _ (c.isOpen.inter os) Set.inter_subset_left
  refine ⟨c', ⟨z, z.property, eq.ge hz⟩, hx, ?_⟩
  let i : C(c'.s, c.s) := .inclusion Set.inter_subset_left
  let g : C(c'.s, U) := ⟨fun y => ⟨f (i y), eq.le y.property.2⟩,
    (f.continuous.comp i.continuous).subtype_mk _⟩
  let probe := (V.testMap U).comp g
  have pt (y) : q.pt (c'.probe y) = probe y := by
    change q.pt (Sp.pt _) = _
    conv => lhs; arg 1; rw [← v.eq]
    rw [Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
    rfl
  exact ⟨{
    view := ⟨fun y => ⟨⟨p (i y), b (g y)⟩, (e (g y)).symm⟩, P.continuous_iff.mpr
      ⟨p.continuous.comp i.continuous, b.continuous.comp g.continuous⟩⟩
    pin _ := rfl
    pt y := (pt y).trans (e (g y))
    sections j := by
      obtain ⟨u, hu⟩ := secs j
      refine ⟨T.a.probePull ℚ E.degree pt
        (E.cell.resB ℚ E.degree probe (V.testMap U) g (fun _ => rfl) u), fun y => ?_⟩
      rw [T.a.evB_probePull ℚ E.degree pt y rfl (e (g y)) ((pt y).trans (e (g y))),
        evB_resB, hu]
      rfl
  }⟩

variable [Geo.Comparison] [Fintype n] [DecidableEq n]
variable {C : DeRhamChart E P} {U : P.Frame n}

/-- Fiber coordinate matrix of sections. -/
@[expose] public def coordinateMatrix (C : DeRhamChart E P) (h : T.Computes)
    {m : Type} (e : m → Z.HN E.degree) (x : A →+* ℂ) :
    Matrix n m ℂ :=
  .of fun j l => v.fiberCoordinates C h (.id ℂ) x (e l) j

variable {v T} (r : MarkedChart v T c) (valid : C.IsCompatible U)

omit [Geo.Comparison] in
/-- Comparison matrix on a coordinate patch. -/
@[expose] public def MarkedChart.comparisonMatrix (U : P.Frame n) (z : c.s) : GL n ℂ :=
  (U (r.view z)).P

include valid

public lemma connectionEquation_iff (h : T.Computes) {m : Type} [Fintype m]
    (e : m → Z.HN E.degree) (b : n → ℂ) :
    ∃ u, ∀ z w, ConnectionEquation c e u z w ↔
      coordinateMatrix v T C h e (c.p z).toRingHom *ᵥ w = (r.comparisonMatrix U z).val *ᵥ b := by
  -- A horizontal Betti section.
  choose u hu using r.sections
  let post := (algebraMap ℚ ℂ).toAddMonoidHom
  refine ⟨∑ j, b j • Z.postS _ E.degree post (u j), fun z w => ?_⟩
  -- Read it on the fiber.
  let s := RingHom.id ℂ
  let x := (c.p z).toRingHom
  let y := (W.coveringPoint (P.lift (r.view z))).val
  let p : P.PointOver y := P.pointOverOfLift (r.view z)
  have pin : x.comp v.r = p.hom := r.pin z
  let a := E.fiber y
  let d := Fiber.std Z x
  let f := C.frames s p a (r.view z) rfl
  have sq := v.at_pin p pin
  let l := T.leg sq a d
  let g := pullB (Sp.pt s) ℂ E.degree l
  have gi : Function.Injective g :=
    (IsBC.map_injective_iff (a.cell.isBC_period s E.degree) (d.cell.isBC_period s E.degree)
      (a' := g) (fun a => (period_pullD s E.degree _ a).symm)).mpr
        (h s sq a d).injective
  have pt : (Sp.map x).pt (Sp.pt s) = c.probe z := by
    rw [Sp.map_pt, Sp.toRingHom_pt]; rfl
  have hor (j) :
      d.π.pullB ℂ E.degree pt (Z.evB ℂ E.degree c.probe z rfl
        (Z.postS _ E.degree post (u j))) = g (f.bc j) := by
    rw [← postS_evB, hu, Along.postS_pullB,
      ← Along.pullB_comp' ℂ E.degree pt (r.pt z) y.hom sq,
      ← a.cart.lcomp_vertLift (d.π.comp' T.a _ sq), Along.pullB_lcomp]
    refine congrArg g ?_
    rw [← Along.postS_pullB, Frames.bc, castB_apply]
    change _ = a.cell.postS _ E.degree post (((E.bettiBasis _).map _) j)
    rw [Basis.map_apply]; rfl
  -- Also read each de Rham section there.
  let coord i := v.fiberCoordinates C h s x (e i)
  have pt' : (Sp.map x).pt (Sp.pt s) = Sp.pt x := pt
  have period_eq (i) :
      d.π.pullB ℂ E.degree pt' (Z.periodN x E.degree (e i)) = g (f.D (coord i)) := by
    refine (d.π.pullB_periodN_complex (e i)).trans ?_
    change d.cell.period s E.degree (d.evalN E.degree (e i)) = _
    rw [(ChartFactorization.coeff_iff _ (coord i) _).mp
      (v.fiberCoordinates_eq h s valid (e i) p pin a d).symm, map_sum, Frames.D_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, map_smul, ChartFactorization.fiberClass_apply, period_pullD]
    rfl
  have matrix : r.comparisonMatrix U z = f.period := by
    rw [MarkedChart.comparisonMatrix, ← valid.reads s p a _ rfl]; rfl
  have left :
      d.π.pullB ℂ E.degree pt' (∑ i, w i • Z.periodN x E.degree (e i)) =
      g (f.D (coordinateMatrix v T C h e x *ᵥ w)) := by
    rw [show coordinateMatrix v T C h e x *ᵥ w = ∑ i, w i • coord i by
      ext j; rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    simp_rw [map_sum, map_smul, period_eq]
  have right :
      d.π.pullB ℂ E.degree pt (Z.evB ℂ E.degree c.probe z rfl
        (∑ j, b j • Z.postS _ E.degree post (u j))) =
      g (f.D ((r.comparisonMatrix U z).val *ᵥ b)) := by
    rw [matrix, Frames.D_period, Frames.B_apply]
    simp_rw [map_sum, map_smul, hor]
  exact ((d.cart.bijective_pullB ℂ E.degree pt).injective.eq_iff).symm.trans
    ((iff_of_eq (congrArg₂ Eq left right)).trans
      (gi.eq_iff.trans f.bijective_D.injective.eq_iff))

end Marks

/-! ## Analytic variation for generators

The dual differential equation gives continuity in the Betti frame and
therefore continuity of the de Rham coordinates.
-/

open Function Filter _root_.Topology

variable {m : Type} [Fintype m]

open OAI.NumberTheory.Transcendence.MumfordTate.M.RH in
open scoped Matrix.Norms.Operator in
lemma dual (f : ℂ → m → ℂ) (z : ℂ) (D : Matrix m m ℂ)
    (step : ∀ v, ∃ g, g z = v ∧ HasDerivAt g (-(D *ᵥ v)) z ∧
      ∀ᶠ w in 𝓝 z, f w ⬝ᵥ g w = f z ⬝ᵥ v) :
    HasDerivAt f (f z ᵥ* D) z := by
  classical
  choose g init dg ev using fun j => step (Pi.single j 1)
  let G w := Matrix.of fun i j => g j w i
  have one : G z = 1 := by ext; simp [G, init, Pi.single_apply, Matrix.one_apply]
  have gd : HasDerivAt G (-D) z := by
    simp only [mulVec_single_one] at dg
    exact matrix_hasDerivAt.mpr fun i j => hasFDerivAtFilter_pi'.mp (dg j) i
  have inv : HasDerivAt (fun w => Ring.inverse (G w)) D z := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : GL m ℂ)
    rw [Units.val_one, ← one] at h
    simpa [Function.comp_def, one] using! h.comp_hasDerivAt z gd
  have h : HasDerivAt (fun w => f z ᵥ* Ring.inverse (G w)) (f z ᵥ* D) z :=
    hasFDerivAtFilter_pi'.mpr fun j => HasDerivAt.fun_sum fun i _ =>
      (matrix_hasDerivAt.mp inv i j).const_mul _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.mpr ev, gd.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (G z) from one.symm ▸ isUnit_one))] with w hw hu
  have e : f w ᵥ* G w = f z := funext fun j => (hw j).trans (by simp)
  rw [← e, vecMul_vecMul, Ring.mul_inverse_cancel _ hu, vecMul_one]

section Slide

variable [Geo.Comparison] [Betti.AnRegular] [Fintype n] [DecidableEq n]
    (ax : AxisCoordinates k A t a)
    {J : Type} [SmallCategory J] {H : Cell J} {F : J ⥤ SchFT A}
    (smooth : ∀ j, Smooth (F.obj j).π)
    (stable : Stable (H.map F) E.degree c.probe)
    {v : ChartFactorization P q} {T : Augmentation E q (H.map F)} {C : DeRhamChart E P} {U : P.Frame n}
    (r : MarkedChart v T c) (valid : C.IsCompatible U) (h : T.Computes)

include ax smooth stable valid

include r in
public lemma continuous_coordinateMatrix {e : m → (H.map F).HN E.degree} {M : ι → Matrix m m A}
    (coeff : ∀ i j, (a i).op H F E.degree (e j) = ∑ l, M i l j • e l) :
    Continuous (fun z => coordinateMatrix v T C h e (c.p z).toRingHom) := by
  classical
  -- S: columns of periods of e in horizontal Betti frame
  let R := r.comparisonMatrix U
  let B z := coordinateMatrix v T C h e (c.p z).toRingHom
  let S z := if hz : z ∈ c.s then (R ⟨z, hz⟩)⁻¹.val * B ⟨z, hz⟩ else 0
  have solve (z : c.s) : (R z).val * S z = B z := by
    dsimp only [S]
    rw [dite_eq_left z.property, Subtype.coe_eta, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  suffices sc : Continuous (fun z : c.s => S z) from
    ((valid.cont.comp r.view.continuous).matrix_mul sc).congr solve
  refine continuous_matrix fun j l => (continuous_apply l).comp
    (continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn (fun z => S z j) c.s from ?_))
  let D i z := (M i).map (c.pt z)
  intro z₀ h₀
  refine (OAI.Analysis.analyticAt_of_matrix_partialDerivatives (fun i z => -(D i z)ᵀ) _ ?_).continuousAt.continuousWithinAt
  filter_upwards [c.isOpen.eventually_mem h₀] with z hz
  intro i
  refine ⟨fun _ _ => (c.hol _ _ hz).continuousAt.neg, ?_⟩
  rw [neg_mulVec, neg_neg, mulVec_transpose]
  have iff (x : c.s) (w b) :
      B x *ᵥ w = (R x).val *ᵥ b ↔ S x *ᵥ w = b := by
    rw [← solve x, ← mulVec_mulVec]
    exact (mulVec_injective_of_isUnit (Units.isUnit (R x))).eq_iff
  suffices d : HasDerivAt (fun y => S (update z i y) j)
      (S (update z i (z i)) j ᵥ* D i z) (z i) by
    rwa [update_eq_self] at d
  refine dual (fun y => S (update z i y) j) (z i) (D i z) (fun w => ?_)
  obtain ⟨g, hg, dg, flat⟩ := coordinate_solution ax smooth stable coeff hz i w
  obtain ⟨b, connection_eq⟩ := connectionEquation_iff r valid h e (S z *ᵥ w)
  have start := (connection_eq _ _).mpr ((iff ⟨z, hz⟩ w _).mpr rfl)
  refine ⟨g, hg, dg, ?_⟩
  filter_upwards [flat] with y hy
  obtain ⟨_, step⟩ := hy
  rw [update_eq_self]
  exact congrFun ((iff ..).mp ((connection_eq ..).mp (step b start))) j

open OAI.NumberTheory.Transcendence.IteratedPeriods KaehlerDifferential

/-- If the sections are the chosen frame, differentiating the comparison
matrix identifies the coefficients of the connection on the chart. -/
public lemma connection_coefficients {e : n → (H.map F).HN E.degree} {M : ι → Matrix n n A}
    (coeff : ∀ i j, (a i).op H F E.degree (e j) = ∑ l, M i l j • e l)
    (id : ∀ z, coordinateMatrix v T C h e (c.p z).toRingHom = 1)
    {ω : Matrix n n Ω[A⁄k]} (fits : IsHorizontalOnDisks c.p (fun z => (r.comparisonMatrix U z).val) ω)
    (b : Basis ι A Ω[A⁄k]) (hb : ∀ i, b i = D k A (t i))
    (z : c.s) (i : ι) (j l : n) :
    c.p z (M i j l) = c.p z (b.repr (ω j l) i) := by
  classical
  -- Axis line through z.
  let y := z.val i
  let L w := update z.val i (y+w)
  have origin : L 0 = z := by dsimp [L, y]; rw [add_zero, update_eq_self]
  have hol : AnalyticAt ℂ L 0 :=
    (OAI.Analysis.analyticAt_update ..).comp (analyticAt_const.add analyticAt_id)
  have ev := hol.continuousAt.eventually (c.isOpen.eventually_mem (origin.symm ▸ z.property))
  let g w : c.s := if hw : L w ∈ c.s then ⟨_, hw⟩ else z
  have ge : (fun w => (g w).val) =ᶠ[𝓝 0] L :=
    ev.mono fun w hw => congrArg Subtype.val (show g w = ⟨_, hw⟩ from dite_eq_left hw)
  have cg : ContinuousAt g 0 :=
    tendsto_subtype_rng.mpr (hol.continuousAt.congr ge.symm)
  let γ : AnalyticDisk k A := ⟨c.pt ∘ L, fun a => (c.hol a _ z.property).comp_of_eq hol origin⟩
  have hit (s) : γ.contractDifferential s = c.p z (b.repr s i) := by
    have vel (j) : γ.contractDifferential (b j) = if j = i then 1 else 0 := by
      rw [hb, γ.contractDifferential_D]
      apply ((γ.hasDerivAt_velocity _).congr_of_eventuallyEq (f₁ := fun w => L w j)
        (ev.mono fun _ hw => (congrFun (c.coord hw) j).symm)).unique
      by_cases e : j = i
      · simp only [L, e, update_self, ite_true]
        exact (hasDerivAt_id' _).const_add _
      · simp only [L, update_of_ne e, ite_eq_right e]
        exact hasDerivAt_const ..
    conv => lhs; rw [← b.sum_repr s]
    have pt : γ.point 0 = c.p z := congrArg c.pt origin
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ =>
      (γ.contractDifferential.map_smulₛₗ (b.repr s j) (b j)).trans (congrArg (_ • ·) (vel j))) ?_
    simp [pt]
  -- Two derivative prescriptions.
  rw [← hit]
  suffices eq : (M i).map (c.p z) = ω.map γ.contractDifferential by
    exact congrArg (fun D => D j l) eq
  let R := r.comparisonMatrix U
  apply (Units.mul_left_inj (R z)).mp
  ext j l
  have hd := fits γ g cg (ge.mono fun _ hw => congrArg c.pt hw) j l
  rw [show g 0 = z from Subtype.ext (ge.eq_of_nhds.trans origin)] at hd
  obtain ⟨u, connection_eq⟩ := connectionEquation_iff r valid h e (Pi.single l 1)
  simp only [id, one_mulVec, mulVec_single_one] at connection_eq
  obtain ⟨p, -, dp, ev⟩ := coordinate_solution ax smooth stable coeff z.property i ((R z).val.col l)
  have dc : HasDerivAt (fun w => p w j) (- ((M i).map (c.p z) * (R z).val) j l) (y+0) := by
    rw [add_zero]
    exact hasFDerivAtFilter_pi'.mp dp j
  refine neg_inj.mp (HasDerivAt.unique ?_ hd)
  refine (dc.comp_const_add y 0).congr_of_eventuallyEq ?_
  have shift : Tendsto (y + ·) (𝓝 (0 : ℂ)) (𝓝 y) := by
    simpa using! ((continuous_const (y := y)).add continuous_id').tendsto (0 : ℂ)
  filter_upwards [ge, shift.eventually ev] with w hw e
  obtain ⟨mem, step⟩ := e
  rw [show g w = ⟨_, mem⟩ from Subtype.ext hw]
  exact congrFun ((connection_eq ..).mp (step u ((connection_eq ..).mpr rfl))).symm j

end Slide
end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
