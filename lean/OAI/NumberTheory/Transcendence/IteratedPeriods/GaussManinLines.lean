module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamCoordinates
import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyBaseChange
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.BettiMarking
import OAI.Analysis.ODE.Linear
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Logic.Equiv.Option
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Gauss–Manin connection along affine lines

Local solutions of the coordinate differential equation are flat in the
Betti marking. Restricting relative periods to complex lines and using
their analyticity gives the Gauss–Manin equation on a principal open.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinLines

open AlgebraicGeometry CategoryTheory Cell Module Matrix Filter LogFam
open PeriodRelations.Adelic
open GaussManin Relative.GenericFiber
open scoped Topology Polynomial

variable {ι n m : Type} [Fintype n] [Fintype m]

/-! ## ODE -/

open MumfordTate.M.RH

open scoped Matrix.Norms.Operator in
lemma hasDerivAt_of_mul_eventuallyEq {z : ℂ} (P : ℂ → Matrix n m ℂ)
    [DecidableEq m] (G : ℂ → Matrix m m ℂ) {D : Matrix m m ℂ}
    (one : G z = 1) (gd : HasDerivAt G (-D) z)
    (eq : ∀ᶠ w in 𝓝 z, P w * G w = P z) :
    HasDerivAt P (P z * D) z := by
  have inv : HasDerivAt (fun w => Ring.inverse (G w)) D z := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : GL m ℂ)
    rw [Units.val_one, ← one] at h
    simpa [Function.comp_def, one] using! h.comp_hasDerivAt z gd
  have h : HasDerivAt (fun w => P z * Ring.inverse (G w)) (P z * D) z :=
    matrix_hasDerivAt.mpr fun i j => HasDerivAt.fun_sum fun k _ =>
      (matrix_hasDerivAt.mp inv k j).const_mul _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eq, gd.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (G z) from one.symm ▸ isUnit_one))] with w hw hu
  rw [← hw, Matrix.mul_assoc, Ring.mul_inverse_cancel _ hu, Matrix.mul_one]

lemma hasDerivAt_of_flatSections {z : ℂ} (M : ℂ → Matrix m m ℂ) (P : ℂ → Matrix n m ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun w => M w i j) z)
    {S : Set ℂ} (mem : S ∈ 𝓝 z)
    (flat : ∀ (U : Set ℂ), z ∈ U → IsOpen U → PathConnectedSpace U → U ⊆ S →
      ∀ (g : m → ℂ → ℂ),
      (∀ i, ∀ w ∈ U, HasDerivAt (g i) (-(∑ j, M w i j * g j w)) w) →
      ∀ w ∈ U, P w *ᵥ (fun i => g i w) = P z *ᵥ (fun i => g i z)) :
    HasDerivAt P (P z * M z) z := by
  classical
  obtain ⟨r,hr,sub,ode⟩ := OAI.Analysis.ODE.Linear.matrix _ ha _ mem
  choose g init deriv using fun j => ode (Pi.single j 1)
  have mz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  let G (w) := Matrix.of fun i j => g j i w
  have one : G z = 1 := by ext; simp [G,init,Pi.single_apply,Matrix.one_apply]
  refine hasDerivAt_of_mul_eventuallyEq _ _ one ?_ ?_
  · rw [← Matrix.mul_one (M z), ← one]
    exact matrix_hasDerivAt.mpr fun i j => deriv j i z mz
  · filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    refine Eq.trans (b := P z * G z) (Matrix.ext fun i j => ?_) (by rw [one,Matrix.mul_one])
    exact congrFun (flat _ mz Metric.isOpen_ball
      (by have := (convex_ball z r).contractibleSpace ⟨_,mz⟩; infer_instance) sub
      (g j) (deriv j) w hw) i

/-! ## Restriction to a complex curve -/

variable [Fintype ι] [Geo.Mixed] [EvalFacts] {B : RationalPrincipalOpen ι}
  (cal : FamilyCalibration) {X : CohomologyFamily B}
  {U : Set (ι → ℂ)} (p : X.Patch n U)

omit [Fintype ι] [Geo.Mixed] [EvalFacts] in
public lemma sectionPeriods_apply (s) (x : U) :
    p.sectionPeriods s x.val = X.periodCoordinates (p.b x) s :=
  dite_eq_left x.property

section

variable {D : ℂ[X]} {f : B.R →+* Loc D}
  {Y : Cell (SchFT (Loc D))}
  (pr : (∀ j, IsProper (Y.X j).π) ∧ (∀ j, Smooth (Y.X j).π))
  {g : Along Y X.cell (Sp.map f)} (cart : g.IsCart)
  {op} (flow : Flow Y X.d op)

include cal pr cart in
omit [Geo.Mixed] [EvalFacts] in
lemma periodCoordinates_eq_of_transport (S : Set ℂ) [PathConnectedSpace S]
    (b : LineProbe D (.id _) S)
    (u : C(S,U)) (sq : ∀ w, (b.eval w).comp f = B.evaluate (p.inc (u w)))
    (r : S → n → ℂ) (a : Y.probeB b.probe ℂ X.d)
    (ha : ∀ w, g.pullB ℂ X.d (Geo.hol_pt_comp (sq w)) (X.vec (p.b (u w)) (r w))
      = Y.evB ℂ X.d b.probe w rfl a)
    (w z : S) : r w = r z := by
  have := CohomologyFamily.stiff_geometry
  have st := Y.stiff_of_smooth b.probe pr.1 pr.2
  let t := PathConnectedSpace.somePath z w
  let v := t.map u.continuous
  have e : X.vec (p.b (u w)) (r z) =
      X.transport ℂ (.mk (v.map p.inc.continuous)) (X.vec (p.b (u z)) (r z)) := by
    rw [← p.travels (.mk v)]
    exact X.vec_transportFrame ..
  apply (X.vec_bijective cal (p.b (u w))).injective
  apply (cart.bijective_pullB ℂ X.d (Geo.hol_pt_comp (sq w))).injective
  rw [ha, e]
  symm
  refine (g.pullB_trPath ℂ X.d st X.stiff t (v.map p.inc.continuous)
    (fun i => Geo.hol_pt_comp (sq (t i))) (Geo.hol_pt_comp (sq z)) _ _).trans ?_
  refine (congrArg _ (ha z)).trans ?_
  exact st.tr_ev ℂ X.d t b.probe t.toContinuousMap (fun _ => rfl) t.source t.target (e₀ := rfl) (e₁ := rfl) a

variable (L : ℂ → ι → ℂ) (ct : Continuous L) {z : ℂ} (hz : L z ∈ U)
  (c : Needle D (.id _) z)
  (sq : ∀ w, Eval D (.id _) w (c.ev w) →
    ∀ hw : L w ∈ U, (c.ev w).comp f = B.evaluate (p.inc ⟨L w,hw⟩))
  (e : m → X.HN)

private def periodMatrix (w : ℂ) : Matrix n m ℂ :=
  Matrix.of fun i j => p.sectionPeriods (e j) (L w) i

include cal in
omit [EvalFacts] in
lemma pullB_periodMatrix_mulVec (w) (hw : L w ∈ U) (σ : Loc D →+* ℂ)
    (hc : σ.comp f = B.evaluate (p.inc ⟨L w,hw⟩)) (v : m → ℂ) :
    g.pullB ℂ X.d (Geo.hol_pt_comp hc)
      (X.vec (p.b ⟨_,hw⟩) (periodMatrix p L e w *ᵥ v)) =
      ∑ i, v i • Y.periodN σ X.d (g.pullN X.d (e i)) := by
  have expand : periodMatrix p L e w *ᵥ v = ∑ i, v i • X.periodCoordinates (p.b ⟨_,hw⟩) (e i) := by
    ext i
    simp [periodMatrix, CohomologyFamily.Patch.sectionPeriods, hw, mulVec, dotProduct, mul_comm]
  simp only [expand, map_sum, map_smul, X.vec_periodCoordinates cal]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (g.periodN_pullN hc _).symm

include cal pr cart flow ct hz sq

omit [EvalFacts] in
lemma hasDerivAt_periodMatrix (M : Matrix m m (Loc D))
    (hM : ∀ j, op (g.pullN X.d (e j)) = ∑ l, M l j • g.pullN X.d (e l)) :
    HasDerivAt (periodMatrix p L e) (periodMatrix p L e z * M.map (c.ev z)) z := by
  refine hasDerivAt_of_flatSections (fun w => M.map (c.ev w)) _ (fun _ _ => c.analytic _)
    (c.eval.and (ct.continuousAt.eventually (p.isOpen.eventually_mem hz))) ?_
  intro S zs o periodCoordinates sub h der w hw
  let b : LineProbe D (.id _) S := ⟨fun w => c.ev w.val, fun w => (sub w.property).1⟩
  let u : C(S,U) := ⟨fun w => ⟨L w.val,(sub w.property).2⟩,
    (ct.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨a,ha⟩ := flow ⟨S,o⟩ b _ M hM h (fun i w => der i w.val w.property)
  exact periodCoordinates_eq_of_transport cal p pr cart S b u (fun w => sq _ (b.spec w) _)
    (fun w => periodMatrix p L e w.val *ᵥ fun i => h i w.val)
    a (fun w => (pullB_periodMatrix_mulVec cal p L e _ _ _ (sq _ (b.spec w) _) _).trans (ha w).symm)
    ⟨w,hw⟩ ⟨z,zs⟩

lemma hasDerivAt_sectionPeriods_on_curve (s : X.HN) :
    DifferentiableAt ℂ (p.sectionPeriods s ∘ L) z ∧
    ∀ (s' : X.HN), op (g.pullN X.d s) = g.pullN X.d s' →
      HasDerivAt (p.sectionPeriods s ∘ L) (p.sectionPeriods s' (L z)) z := by
  classical
  have := CohomologyBaseChange.finite .all X.good X.d
  obtain ⟨t,tsp⟩ := Module.Finite.fg_top (R := B.R) (M := X.HN)
  let I := insert s t
  let e (i : I) := i.val
  let j : I := ⟨s, Finset.mem_insert_self ..⟩
  have span : Submodule.span B.R (Set.range e) = ⊤ := by
    apply top_unique
    rw [← tsp]
    exact Submodule.span_mono fun a ha => ⟨⟨a, Finset.mem_insert_of_mem ha⟩,rfl⟩
  have baseChange : IsBC f (g.pullN X.d) := (CohomologyBaseChange.full X.good X.d).1 _ cart
  have gen : Submodule.span (Loc D) (Set.range (g.pullN X.d ∘ e)) = ⊤ := by
    rw [← Submodule.spanMap_span_range, span, baseChange.spanMap_top]
  choose col eq using fun i => (Submodule.mem_span_range_iff_exists_fun (Loc D)).mp
    (show op (g.pullN X.d (e i)) ∈ Submodule.span _ (Set.range (g.pullN X.d ∘ e)) by rw [gen]; trivial)
  let M := Matrix.of fun l i => col i l
  let v l := c.ev z (col j l)
  have dc : HasDerivAt (p.sectionPeriods s ∘ L) (periodMatrix p L e z *ᵥ v) z :=
    hasDerivAt_pi.mpr fun k => matrix_hasDerivAt.mp
      (hasDerivAt_periodMatrix cal p pr cart flow L ct hz c sq e M (fun i => (eq i).symm)) k j
  refine ⟨dc.differentiableAt, fun s' hs => dc.congr_deriv ?_⟩
  let x : U := ⟨L z,hz⟩
  have h := sq z c.here hz
  rw [show L z = x.val from rfl, sectionPeriods_apply]
  apply (X.vec_bijective cal (p.b x)).injective
  apply (cart.bijective_pullB ℂ X.d (Geo.hol_pt_comp h)).injective
  rw [pullB_periodMatrix_mulVec cal p L e z hz _ h, X.vec_periodCoordinates cal]
  change _ = g.pullB _ _ _ (X.cell.periodN _ _ s')
  rw [← g.periodN_pullN h, ← hs, show s = e j from rfl, ← eq j]
  simp [v]

end

/-! ## Axes -/

section

omit [Fintype ι] [Geo.Mixed] [EvalFacts]

variable [DecidableEq ι]

local notation "P" => MvPolynomial ι ℚ

variable (B)

def coordinatePolynomialEquiv (i : ι) : (MvPolynomial {j // j ≠ i} ℚ)[X] ≃ₐ[ℚ] P :=
  (MvPolynomial.optionEquivLeft ℚ _).symm.trans
    (MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe i))

public def coordinateAxis (i : ι) : Axis B.R where
  B := MvPolynomial {j // j ≠ i} ℚ
  poly := (algebraMap P B.R).comp (coordinatePolynomialEquiv i).toAlgHom.toRingHom
  ét := RingHom.Etale.stableUnderComposition _ _
    (.of_bijective (coordinatePolynomialEquiv i).bijective) (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway B.poly))

lemma isSlice_coordinateAxis {D : ℂ[X]} {f : B.R →+* Loc D}
    (i) (x : ι → ℂ)
    (h : f (B.coordinate i) = coord D) (c : ∀ j, j ≠ i → f (B.coordinate j) = Loc.c D (x j)) :
    (coordinateAxis B i).Slice f := by
  refine ⟨?_, (MvPolynomial.aeval (fun j => x j.val)).toRingHom, ?_⟩
  · change f (algebraMap P _ (coordinatePolynomialEquiv i Polynomial.X)) = _
    simpa [coordinatePolynomialEquiv, RationalPrincipalOpen.coordinate] using h
  · unfold Axis.const coordinateAxis
    ext : 1
    · exact Subsingleton.elim ..
    rename_i j
    change f (algebraMap P _ (coordinatePolynomialEquiv i (Polynomial.C (.X j)))) = Loc.c D (MvPolynomial.aeval _ (.X j))
    simpa [coordinatePolynomialEquiv, RationalPrincipalOpen.coordinate] using c j.val j.property

end

section

omit [Geo.Mixed] [EvalFacts]

def line (x : ι → ℂ) (z : ℂ) (v : ι → ℂ) (w) := x + ((w-z):ℂ) • v

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma line_apply_origin (x z v) : line (ι := ι) x z v z = x := by simp [line]

open Polynomial in
omit [Fintype ι] in
lemma exists_lineSpecialization (x : B.domain) (z : ℂ) (v : ι → ℂ) :
    ∃ (D : ℂ[X]) (f : B.R →+* Loc D) (c : Needle D (.id _) z),
      (∀ w, Eval D (.id _) w (c.ev w) →
        ∀ hw : line x.val z v w ∈ B.domain,
        (c.ev w).comp f = B.evaluate ⟨line x.val z v w,hw⟩) ∧
      ∀ i, z = x.val i → v = Pi.single i 1 → (coordinateAxis B i).Slice f := by
  let F := fun i => C (x.val i) + (Polynomial.X - C z) * C (v i)
  have eval (w i) : (F i).eval w = line x.val z v w i := by simp [F,line]
  let σ : MvPolynomial ι ℚ →+* _ := (MvPolynomial.aeval F).toRingHom
  have ez : (evalRingHom z).comp σ = (MvPolynomial.aeval x.val).toRingHom := by
    ext <;> simp [σ,eval,line_apply_origin]
  let D := σ B.poly
  have hz : z ∈ Domain D (.id _) := by
    rw [Domain, Set.mem_ofPred_eq, eval₂_id]
    rw [show D.eval z = _ from DFunLike.congr_fun ez B.poly]
    exact x.property
  obtain ⟨c⟩ := Needle.exists_of_mem hz
  let f : B.R →+* Loc D := IsLocalization.Away.lift B.poly
    (g := (Loc.pol D).comp σ) (Loc.unit D)
  have t (i) : f (B.coordinate i) = Loc.pol D (F i) := by
    rw [RationalPrincipalOpen.coordinate]; unfold f
    rw [IsLocalization.Away.lift_eq]
    simp [σ]
  refine ⟨D,f,c,?_,?_⟩
  · intro w hw m
    refine B.hom_ext _ _ fun i => ?_
    rw [RingHom.comp_apply, t, B.evaluate_coordinate]
    have q := Loc.poly (c.ev w)
    rw [hw.1,hw.2] at q
    exact (DFunLike.congr_fun q (F i)).trans (eval w i)
  · rintro i rfl rfl
    refine isSlice_coordinateAxis B i x.val ?_ ?_
    · rw [t]; simp [F,coord,Loc.pol]
    intro j hj
    rw [t]; simp [F,hj,Loc.pol_C]

end

/-! ## Diagram case -/

variable {J : Type} [SmallCategory J]
  (W : Cell J) (F : J ⥤ SchFT B.R)
  (sm : ∀ j, Smooth (F.obj j).π) (pr : ∀ j, IsProjective (F.obj j).π)
  (d : ℤ)

public abbrev familyOfDiagram (sm : ∀ j, Smooth (F.obj j).π)
    (pr : ∀ j, IsProjective (F.obj j).π) (d : ℤ) : CohomologyFamily B :=
  ⟨W.map F,d,fun _ => sm _,fun _ => pr _⟩

variable [DecidableEq ι] [Betti.AnRegular]
  (q : (familyOfDiagram W F sm pr d).Patch n U)

include cal

lemma sectionPeriods_on_line (x : U) (s) (z : ℂ) (v : ι → ℂ) :
    DifferentiableAt ℂ (q.sectionPeriods s ∘ line x.val z v) z ∧
    ∀ i, z = x.val i → v = Pi.single i 1 →
      HasDerivAt (q.sectionPeriods s ∘ line x.val z v)
        (q.sectionPeriods ((coordinateAxis B i).op W F d s) x.val) z := by
  obtain ⟨D,f,c,h,r⟩ := exists_lineSpecialization (q.inc x) z v
  let G := SFT.baseChangeDiag F (Sp.map f)
  let b : SFT.CartNat _ G F := SFT.cartNat F (Sp.map f)
  have sm' (j) : Smooth (G.obj j).π :=
    MorphismProperty.of_isPullback (b.app j).pb (sm j)
  have pr' (j) : IsProper (G.obj j).π :=
    MorphismProperty.of_isPullback (b.app j).pb (by have := pr j; exact IsProjective.isProper _)
  have cont : Continuous (line x.val z v) := by unfold line; fun_prop
  obtain ⟨a,k⟩ := hasDerivAt_sectionPeriods_on_curve cal q ⟨fun _ => pr' _,fun _ => sm' _⟩
    (W.isCart_cartAlong b) (FlowProof.flow_cell G sm' W d) _ cont
    (by rw [line_apply_origin]; exact x.property) c (fun w hw m => h w hw (q.sub m)) s
  rw [line_apply_origin] at k
  exact ⟨a, fun i e e' => k _ ((coordinateAxis B i).natural W (r i e e') b sm sm' s)⟩

private lemma analytic_sectionPeriods (s) : AnalyticOnNhd ℂ (q.sectionPeriods s) U := by
  intro x hx
  apply Surface.Supplement.Hartogs.analytic
  filter_upwards [q.isOpen.eventually_mem hx] with y hy v
  unfold LineDifferentiableAt
  simpa [Function.comp_def,line] using (sectionPeriods_on_line cal W F sm pr d q ⟨y,hy⟩ s 0 v).1

lemma fderiv_sectionPeriods_coordinate (x : U) (s) (i) :
    fderiv ℂ (q.sectionPeriods s) x.val (Pi.single i 1) =
      (familyOfDiagram W F sm pr d).periodCoordinates (q.b x) ((coordinateAxis B i).op W F d s) := by
  have an := analytic_sectionPeriods cal W F sm pr d q s _ x.property
  have a := (sectionPeriods_on_line cal W F sm pr d q x s _ _).2 i rfl rfl
  rw [sectionPeriods_apply] at a
  refine HasDerivAt.unique ?_ a
  have ln : HasDerivAt (line x.val (x.val i) (Pi.single i 1)) (Pi.single i 1) (x.val i) := by
    unfold line
    simpa using (((hasDerivAt_id' (x.val i)).sub_const (x.val i)).smul_const (Pi.single i 1 : ι → ℂ)).const_add x.val
  apply HasFDerivAt.comp_hasDerivAt _ _ ln
  rw [line_apply_origin]
  exact an.differentiableAt.hasFDerivAt

public theorem isGaussManin : IsGaussManin (familyOfDiagram W F sm pr d) (fun i => (coordinateAxis B i).op W F d) where
  analytic := analytic_sectionPeriods cal W F sm pr d
  deriv p s x v := by
    have hv : (∑ i, v i • (Pi.single i 1 : ι → ℂ)) = v := by
      ext; simp [Pi.single_apply]
    conv_lhs =>
      rw [← hv, map_sum]
    simp_rw [map_smul, fderiv_sectionPeriods_coordinate cal]
    rfl

end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinLines
