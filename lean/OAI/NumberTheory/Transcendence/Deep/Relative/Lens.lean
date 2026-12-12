module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Match

/-!
# Evaluation to integral periods

We evaluate a chart model class in period cohomology at an ordinary
point over a ring A. Our test objects (`Lens`) have a pair of bases:
a period base mapping into A and supplying an integral system of
roots of the chart parameter. The evaluation at finite precision is
natural under such data (with roots respected to the requisite precision).

For planets, this plus primitive comparison realizes a pool of period
tensors intrinsically characterized by evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PM Arith.Local PX
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

attribute [local instance] SchemeU.action
attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

/-- Test datum: ordinary point and roots at an arithmetic base pair. -/
structure Lens (S : Stage) (p : ℕ) [Fact p.Prime] (d : Side) where
  A : Type
  R : Type
  [ringA : CommRing A]
  [ringR : CommRing R]
  [rational : Algebra ℚ A]
  [font : FontaineBase p R]
  incl : R →+* A
  x : A
  onPt : S.On x
  z : A
  locates : Locates d x z
  zs : RootSeq p R
  begins : incl (zs.z 0) = z

variable {S : Stage} {p : ℕ} [Fact p.Prime] {d : Side}
    {K : TraceKit S.base.line S.a} (D : ChartModel S p (chart S d))

namespace Lens

attribute [instance] ringA ringR rational font

variable (L : Lens S p d)

abbrev fiber := S.fibers L.x

/-- The valuation-site pair, right side simply the arithmetic base. -/
@[implicit_reducible]
def pair : S.J ⥤ PairScheme where
  obj i := .mk ((L.fiber.obj i).π ≫ Sp.map L.incl)
  map f := ⟨(L.fiber.map f).hom, 𝟙 _,
    ((L.fiber.map f).over_assoc _).trans (Category.comp_id _).symm⟩
  map_id _ := Arrow.hom_ext _ _ (congrArg SFT.Hom.hom (L.fiber.map_id _)) rfl
  map_comp _ _ := Arrow.hom_ext _ _ (congrArg SFT.Hom.hom (L.fiber.map_comp ..))
    (Category.id_comp _).symm

instance pairOK (i) : ValOK p (L.pair.obj i) :=
  .of_field p ((L.fiber.obj i).π ≫ Sp.map (algebraMap ℚ L.A))

abbrev base : ValBase L.pair L.R :=
  .mk (fun _ => 𝟙 _) (fun _ => Category.id_comp _)

abbrev cut (m : ℕ) := Cut.fine m

abbrev param : ℤ[X] →+* L.R := integralAt (p * L.zs.z 0)

lemma incl_param : L.incl.comp L.param = integralAt (p * L.z) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  simp [param, integralAt, L.begins]

abbrev atPt : S.At (chart S d) L.x L.z := L.locates.atPt L.onPt

abbrev toModel := D.pointCart L.atPt

lemma toModel_over (i) :
    ((L.toModel D).app i).hom ≫ (D.G.obj i).π =
      (L.pair.obj i).hom ≫ Sp.map L.param := by
  change _ = (_ ≫ Sp.map L.incl) ≫ _
  rw [Category.assoc, ← Sp.map_comp, L.incl_param]
  exact D.pointCart_over ..

/-- Centers, canonical by projectivity. -/
@[implicit_reducible]
def centers : LogCenters L.pair .small (SchemeU.totalLog (SchemeU.fam D.G)) where
  j i := ((L.toModel D).app i).hom
  comm f := ((L.toModel D).toNat.naturality f).symm
  hc i := by
    have := D.projective i
    have := IsProjective.isProper (D.G.obj i).π
    exact @HasCenter.ofProper _ _ _ _ _ _ this _ (L.toModel_over D i)
  trivialAt i x := LogSch.trivialAt_units _ _

lemma compatible :
    (SchemeU.chart D.G).post (L.centers D).pl = (L.base.pre L.param).chart := by
  rw [ValBase.pre_chart]
  apply (L.centers D).natural_chart
  intro i
  rw [SchemeU.geom_chart]
  exact ((L.toModel_over D i).trans
    (congrArg (fun f => _ ≫ f) (Category.id_comp _).symm))

variable (m : ℕ)

abbrev lift (N : ℕ∞) : ℤ[X] →+* PD p L.R (cut m).len N := liftParam L.zs _ N

lemma lower_lift {M N : ℕ∞} (h : M ≤ N) :
    (PD.lower le_rfl h).comp (L.lift m N) = L.lift m M := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  simp only [lift, RingHom.comp_apply, liftParam_X, map_mul, map_natCast, RootSeq.lower_teich]

lemma proj_lift (n : ℕ) (a) : PD.proj n (L.lift m ⊤ a) = L.lift m n a :=
  DFunLike.congr_fun (L.lower_lift m le_top) a

variable (n : ℕ)

lemma reduces (a) : Reduces p (cut m) n (L.lift m n a) (L.param a) := by
  revert a
  rw [Reduces.ringHom]
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  rw [RingHom.comp_apply, RingHom.comp_apply, param, integralAt_X, lift, liftParam_X, map_mul,
    map_mul, map_natCast, map_natCast]
  congr 1
  exact Reduces.of (by rw [Ainf.θmod_eq, L.zs.θ_tilt, PadicFinish.mod_of])

lemma lift_nilpotent : L.lift m n X ^ n = 0 := by
  rw [lift, liftParam_X, mul_pow, PD.killed, zero_mul]

abbrev residue := (L.centers D).pl.post (anchorMap p (cut m) n L.pair)

abbrev charting :=
  (constChart p (cut m) n L.base).pre (basicMap p (cut m) n (L.lift m n))

lemma square :
    (SchemeU.chart D.G).post (L.residue D m n) = (L.charting m n).source.post
      (vCoeffs p (cut m) n L.pair).red := by
  change ((SchemeU.chart D.G).post (L.centers D).pl).post (anchorMap p (cut m) n L.pair) = _
  rw [L.compatible]
  exact (source_basic _ _ _ _ _ _ (L.reduces m n)).symm

/-- Evaluation on coefficients. -/
abbrev evaluate : TrayCoeffs.Map (L.centers D).sitesMap (D.tray m) (vPlus p (cut m) n L.pair) :=
  (SchemeU.chart D.G).valid_basic.eval (cut m).len _ _ (L.square D m n)

abbrev values := (vPlus p (cut m) n L.pair).hcell S.markCell S.r

abbrev eval : D.H m →+ L.values m n :=
  (L.evaluate D m n).arrow.hcell S.markCell S.r

lemma evaluate_scal :
    (SchemeU.scal D.G m).Maps (scalPlus p (cut m) n L.base)
      (L.lift m n) (L.evaluate D m n).cdga.arrow := by
  rw [CDGACoeffs.ConstMap.Maps, SchemeU.scal, ← TrayCoeffs.Chart.post_scal,
    evaluate, PLRingCoeffs.Chart.Valid.eval_base, TrayCoeffs.Chart.post_scal,
    charting, scal_basic]
  rfl

lemma eval_smul (a : ℤ[X]) (y) : L.eval D m n (a • y) =
    (scalPlus p (cut m) n L.base).act (L.lift m n a) (L.eval D m n y) :=
  (L.evaluate_scal D m n).hcell_act_map a y

variable {n} {L' : Lens S p d}

lemma comp_evaluate {n'} {g}
    (u : TrayCoeffs.Map g (vCoeffs p (cut m) n L.pair) (vCoeffs p (cut m) n' L'.pair))
    (h : (L.charting m n).post u = L'.charting m n')
    (e : u.res.arrow.comp (L.residue D m n).arrow = (L'.residue D m n').arrow) :
    (u.plus (le_refl (cut m).len)).arrow.comp (L.evaluate D m n).arrow =
      (L'.evaluate D m n').arrow := by
  rw [← TrayCoeffs.Arrow.comp_id (L'.evaluate D m n').arrow,
    ← TrayCoeffs.Map.id_arrow, ← (SchemeU.chart D.G).UBmap_id]
  apply PLRingCoeffs.Chart.Valid.eval_naturality
  · exact h
  · simpa using e

lemma lower_eval {n'} (h : n' ≤ n) (y) :
    (lowerPlus p L.pair (le_refl (cut m)) h).arrow.hcell S.markCell S.r (L.eval D m n y) =
      L.eval D m n' y := by
  rw [eval, eval, ← AddMonoidHom.comp_apply, ← TrayCoeffs.Arrow.hcell_comp,
    lowerPlus, L.comp_evaluate D m (L' := L) (n' := n')]
  · rw [charting, ← TrayCoeffs.Chart.post_pre, lower_constChart, TrayCoeffs.Chart.pre_pre,
      lower_basicMap, L.lower_lift]
  · rw [residue, residue, PLRingCoeffs.Map.post_arrow, ← PLRingCoeffs.Arrow.comp_assoc,
      ← PLRingCoeffs.Map.pre_arrow, lowerMap_anchor, PLRingCoeffs.Map.post_arrow]

structure Map (n : ℕ) (L L' : Lens S p d) where
  left : L.A →+* L'.A
  right : L.R →+* L'.R
  comm : L'.incl.comp right = left.comp L.incl
  x : left L.x = L'.x
  zs : right (L.zs.z n) = L'.zs.z n

namespace Map

variable {L} (f : Map n L L')

abbrev cart : SFT.CartNat (Sp.map f.left) L'.fiber L.fiber := S.changeCart f.left f.x

def pair : L'.pair ⟶ L.pair where
  app i := ⟨(f.cart.app i).hom, Sp.map f.right, by
    change (f.cart.app i).hom ≫ _ ≫ _ = ((L'.fiber.obj i).π ≫ _) ≫ Sp.map f.right
    rw [Category.assoc, (f.cart.app i).over_assoc, ← Sp.map_comp, ← Sp.map_comp, f.comm]⟩
  naturality _ _ a := Arrow.hom_ext _ _ (f.cart.toNat.naturality a)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma base : L.base.pull f.pair = L'.base.pre f.right :=
  ValBase.ext (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

lemma lift : (PD.map p (cut m).len n f.right).comp (L.lift m n) = L'.lift m n := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  rw [RingHom.comp_apply, Lens.lift, Lens.lift, liftParam_X, liftParam_X, map_mul, map_natCast,
    RootSeq.map_teich, RootSeq.teich_eq_of_eq (x := L.zs.map f.right) f.zs]

lemma pl : (L'.centers D).pl.arrow =
    ((valPL .small).preMap f.pair).arrow.comp (L.centers D).pl.arrow :=
  (L'.centers D).natural_pl_left _ _ (fun i => (D.pointCart_change f.left f.x _ _ i).symm)

abbrev pull : L.values m n →+ L'.values m n :=
  (pullPlus p (cut m) n f.pair).arrow.hcell S.markCell S.r

lemma pull_eval (y) : f.pull m (L.eval D m n y) = L'.eval D m n y := by
  rw [pull, eval, eval, ← AddMonoidHom.comp_apply, ← TrayCoeffs.Arrow.hcell_comp,
    pullPlus, L.comp_evaluate D m (L' := L') (n' := n)]
  · rw [charting, ← TrayCoeffs.Chart.post_pre, constChart_natural _ _ _ _ _ _ _ f.base,
      TrayCoeffs.Chart.pre_pre, map_basicMap, f.lift]
  · rw [residue, residue, PLRingCoeffs.Map.post_arrow, ← PLRingCoeffs.Arrow.comp_assoc,
      ← PLRingCoeffs.Map.pre_arrow, pull_anchorMap, PLRingCoeffs.Map.post_arrow,
      PLRingCoeffs.Map.post_arrow, PLRingCoeffs.Arrow.comp_assoc, f.pl D]

end Map

abbrev EtZ := (S.atPt L.x).ETZ p S.r
abbrev coeff (N : ℕ∞) := PD p L.R (cut m).len N
abbrev tensors := L.coeff m ⊤ ⊗[ℤ_[p]] L.EtZ
abbrev diagramEt : L.EtZ ≃ₗ[ℤ_[p]] S.markCell.ETZX (left L.pair) p S.r :=
  S.markCell.mapETZX L.fiber (SFT.forget _) p S.r
abbrev diagram : L.tensors m ≃ₗ[L.coeff m ⊤]
    Periods p (cut m) L.pair L.R S.markCell S.r :=
  L.diagramEt.baseChange _ _ _ _

variable (n : ℕ)

abbrev period : L.tensors m →+ L.values m n :=
  (PM.period p (cut m) n L.base S.markCell S.r).comp
    (L.diagram m).toLinearMap.toAddMonoidHom

lemma period_apply (x) :
    L.period m n x = PM.period p (cut m) n L.base S.markCell S.r (L.diagram m x) := rfl

lemma period_smul (a : L.coeff m ⊤) (x) :
    L.period m n (a • x) = (scalPlus p (cut m) n L.base).act
      (PD.proj n a) (L.period m n x) := by
  rw [period_apply, map_smul]
  exact PM.period_smul ..

def Sound : Prop := Correct p (cut m) L.base S.markCell S.r

namespace Sound

variable {L m} (h : L.Sound m)
include h

lemma ext {x y} (e : ∀ n, L.period m n x = L.period m n y) : x = y :=
  (L.diagram m).injective (Correct.unique h e)

lemma kernel {x y} (e : L.period m n x = L.period m n y) :
    ∃ z, p^n • z = x - y := by
  obtain ⟨w, hw⟩ := (Correct.kernel h n (L.diagram m (x - y))).mp
    (show L.period m n (x-y) = 0 by rw [map_sub, e, sub_self])
  obtain ⟨z, rfl⟩ := (L.diagram m).surjective w
  exact ⟨z, (L.diagram m).injective (by rwa [map_nsmul])⟩

lemma exists_token (y : D.H m) :
    ∃ x, ∀ n, L.period m n x = L.eval D m n y := by
  obtain ⟨w, hw⟩ := Correct.realize h (fun n => L.eval D m n y)
    (fun k => L.lower_eval D m k y)
  obtain ⟨x, rfl⟩ := (L.diagram m).surjective w
  exact ⟨x, hw⟩

def token (y : D.H m) : L.tensors m := (h.exists_token D y).choose

lemma period_token (y : D.H m) :
    L.period m n (h.token D y) = L.eval D m n y :=
  (h.exists_token D y).choose_spec n

def stamp : D.H m →ₛₗ[L.lift m ⊤] L.tensors m where
  toFun := h.token D
  map_add' x y := h.ext fun _ => by rw [map_add, period_token, period_token, period_token, map_add]
  map_smul' a x := h.ext fun _ => by
    rw [period_smul, period_token, period_token, proj_lift, eval_smul]

lemma period_stamp (y) : L.period m n (h.stamp D y) = L.eval D m n y :=
  h.period_token D n y

end Sound

end Lens

section
variable (m : ℕ) [Primitive.{0, 0}]

namespace Planet
variable (P : Planet S K p) (h : P ∈ cap d)

abbrev lens (h : P ∈ cap d) : Lens S p d where
  A := P.field
  R := P.V
  incl := P.incl
  x := P.x
  onPt := P.onPt
  z := P.z d
  locates := P.locates d
  zs := P.zs h
  begins := P.zs_zero h

lemma sound : (P.lens h).Sound m := by
  apply Primitive.correct (V := P.V)
  intro x
  let Y := (S.fibers P.x).obj (S.markCell.X x)
  exact ⟨⟨Y.π, 𝟙 _, (Category.comp_id _).symm⟩, inferInstanceAs (IsSFT Y.π),
    inferInstanceAs (IsProper (𝟙 (Sp (P.V : Type)))), rfl⟩

end Planet

variable (K) in
def basin : Pool K D m :=
  fun P h => (P.sound m h).stamp D

lemma basin_period (P : Planet S K p) (h : P ∈ cap d) (n : ℕ) (y) :
    (P.lens h).period m n (basin K D m P h y) = (P.lens h).eval D m n y :=
  (P.sound m h).period_stamp D n y

lemma basin_stable : (basin K D m).Stable :=
  fun _ _ _ _ => rfl

end

/-! ## Marker test

Pull periods and evaluation to the pair with model on the right,
to apply the Reader hypothesis.
-/

namespace Edge
variable (S)
variable (M : Beacon.Model S.beacon (prime p))
    (g : K.Arrow (.gauss _ p)) (xs : XRoot p)

abbrev lens : Lens S p .left :=
  Planet.lens _ (belt_sub .left (gauss_belt g xs))

abbrev dataL : ChartModel S p (chart S .left) := ofBeacon S p M

def project : edge S p M ⟶ (lens S g xs).pair where
  app i := ⟨𝟙 _, (edgeBase S p M).π i, (Category.id_comp _).trans (edge_sq S p M i).symm⟩
  naturality _ _ f := Arrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
    (((edgeRight S p M).map f).over.trans (Category.comp_id _).symm)

lemma project_base :
    (lens S g xs).base.pull (project S M g xs) = edgeBase S p M :=
  ValBase.ext fun _ => Category.comp_id _

private lemma sites {J : Type*} [Category* J] {X Y : J ⥤ PairScheme} {Z : J ⥤ Scheme.{0}}
    (c : Centers Y .small Z) (η : X ⟶ Y) (j : X ⋙ Arrow.rightFunc ⟶ Z)
    (w : ∀ i, (η.app i).left ≫ c.j i = (X.obj i).hom ≫ j.app i) :
    (etToZar.pre Z).comp ((etSites.preMap j).comp (valRight.pre X)) =
      c.zar.comp (valSites.preMap η) := by
  rw [← c.pull_zar, ← Centers.zar_et, (c.pull η).et_small j w]

lemma cen (i) : ((lens S g xs).centers (dataL S M)).inc i =
    (((dataL S M).pointCart (S.at_aff (PX.Xc p))).app i).hom := rfl

lemma project_sites :
    edgeSites S p M =
      ((lens S g xs).centers (dataL S M)).sitesMap.comp (valSites.preMap (project S M g xs)) := by
  exact sites ((lens S g xs).centers (dataL S M)).toCenters (project S M g xs)
    (edgeModel S p M).toNat (fun i => (Category.id_comp _).trans
      ((cen S M g xs i).trans (edge_comp_model S p M i).symm))

variable (m n : ℕ)

abbrev pull := pullPlus p (Lens.cut m) n (project S M g xs)

lemma pull_scal :
    (scalPlus p (Lens.cut m) n (lens S g xs).base).Maps
      (scalPlus p (Lens.cut m) n (edgeBase S p M))
      (.id _) (pull S M g xs m n).cdga.arrow := by
  have h := pull_scalPlus p (Lens.cut m) n _ _ _ _
    ((project_base S M g xs).trans (edgeBase S p M).pre_id.symm)
  rw [show PD.map p _ _ (.id _) = RingHom.id _ from RingHom.ext PD.map_id] at h
  exact h

lemma pull_eval (y) (h : Reads S p M m n y) :
    (pull S M g xs m n).hcell S.markCell S.r ((lens S g xs).eval (dataL S M) m n y) =
      period p (Lens.cut m) n (edgeBase S p M) S.markCell S.r
        (1 ⊗ₜ[ℤ_[p]] gaussMarker S p M) := by
  rw [Reads, project_sites S M g xs] at h
  have k := h ((pull S M g xs m n).cdga.comp ((lens S g xs).evaluate (dataL S M) m n).cdga) _
    ((pull_scal S M g xs m n).comp ((lens S g xs).evaluate_scal (dataL S M) m n))
    ((lens S g xs).lift_nilpotent m n)
  rw [CDGACoeffs.Map.hcell_comp] at k
  exact k

end Edge

/-- Recognize a marker after pulling along a pair map which is
an étale cohomology equivalence. -/
lemma Lens.detect_marker (L : Lens S p d) (m n : ℕ)
    {Y : S.J ⥤ PairScheme} [Admissible p Y]
    (u : ValBase Y L.R) (h : Correct p (cut m) u S.markCell S.r)
    (η : Y ⟶ L.pair) (he : L.base.pull η = u)
    (hb : Function.Bijective (S.markCell.natETZX p S.r (leftMap η)))
    (x : L.tensors m) (a : L.EtZ) (b)
    (hw : S.markCell.natETZX p S.r (leftMap η) (L.diagramEt a) = b)
    (e : (pullPlus p (cut m) n η).hcell S.markCell S.r (L.period m n x) =
      PM.period p (cut m) n u S.markCell S.r (1 ⊗ₜ[ℤ_[p]] b)) :
    ∃ z, p^n • z = x - (1 ⊗ₜ[ℤ_[p]] a) := by
  let f := (L.diagram m).trans ((LinearEquiv.ofBijective _ hb).baseChange _ _ _ _)
  obtain ⟨v, hv⟩ := (h.kernel n (f (x - 1 ⊗ₜ[ℤ_[p]] a))).mp (by
    rw [period_apply, pull_period', he] at e
    rw [map_sub, map_sub, sub_eq_zero]
    refine e.trans ?_
    rw [← hw]
    simp [f, diagram])
  obtain ⟨z, rfl⟩ := f.surjective v
  exact ⟨z, f.injective (by rw [map_nsmul, hv])⟩

lemma basin_notes [Primitive.{0, 0}] (M : Beacon.Model S.beacon (prime p)) (m : ℕ) :
    (basin K (Edge.dataL S M) m).Notes := by
  intro g xs n y h
  have t : (Edge.lens S g xs).period m n ((basin K (Edge.dataL S M) m).atGauss g xs y) =
      (Edge.lens S g xs).eval (Edge.dataL S M) m n y :=
    basin_period ..
  refine (Edge.lens S g xs).detect_marker m n (edgeBase S p M)
    (Primitive.correct _ _ (good_edge S p M) _) (Edge.project S M g xs)
    (Edge.project_base S M g xs) ?_ _ _ (gaussMarker S p M) ?_ ?_
  · change Function.Bijective (S.markCell.natETZX p S.r (𝟙 (left (edge S p M))))
    simp [Function.bijective_id]
  · change S.markCell.natETZX p S.r (𝟙 (left (edge S p M))) (gaussMarker S p M) = _
    simp
    rfl
  · rw [t]; exact Edge.pull_eval S M g xs m n y h

end OAI.NumberTheory.Transcendence.Deep.Rel
