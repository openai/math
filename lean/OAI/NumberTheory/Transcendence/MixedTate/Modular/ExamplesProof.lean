module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.MotivicRegulator
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreSpec
public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiBase
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveOne
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Strict

/-! # Finishing the construction of the modular zeta extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta
open MixedTate.Modular Cell Elliptic Kernel Groups

abbrev sqb := algebraMap ℚ qbar
abbrev sqmap := Sp.map sqb

section

variable {M : ℕ} (X : CurveModel M)

abbrev geomY := X.Y'.baseChange sqmap

lemma affine_geomY : IsAffine (geomY X).X := by infer_instance

lemma curve_geomY : IsCurve (geomY X).toSFT where
  smooth := by infer_instance
  dim x := (Scheme.Hom.rdim_baseChange (X.Y.cart sqmap).pb x).trans (X.dim_Y _)
  conn := by
    let e : (geomY X).pt qfiber ≃ₜ X.Y.pt Qc := (X.Y.cart sqmap).ptHomeo
      (Along.change_pt (Subsingleton.elim ..))
    have := X.surj_u.pathConnectedSpace (continuous_iff_continuousAt.mpr
      fun z => (X.chart_u_upper z).continuousAt)
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous

end

abbrev G := Gauge qbarMap

/-- The kernel for the path tests. -/
def Silent (g : G) : Prop :=
  ∀ v : RegPathTest.Obj, v.sys.T g = 1

abbrev par : G := qbarHodgeGauge (-1,-1)
def par' (g : G) : G := g * par * g⁻¹
def comm (g : G) : G := par' g * par

variable {a : Type} [Fintype a] [DecidableEq a] {g : G}

lemma act_ext (g h : G) {Y : Cell (SchFT qbar)} {i : ℤ}
    (r : Y.Frames qbarMap i a)
    (e : r.nsys.T g = r.nsys.T h) : g.act Y i = h.act Y i := by
  apply (LinearMap.toMatrix (r.b.baseChange ℂ) (r.b.baseChange ℂ)).injective
  exact congrArg Units.val e

variable [ZetaDeck]

lemma par_sq : par * par = 1 := by
  refine Gauge.ext (funext fun Y => funext fun i => act_ext _ _ (Y.frames qbarMap i) ?_)
  change Gauge.gl _ _ _ _ = Gauge.gl 1 _ _ _
  rw [Gauge.mul_gl, Gauge.one_gl, par, qbarHodgeGauge, Frames.gl_hodgeGauge, ← map_mul]
  simp
  exact map_one (Y.frames qbarMap i).hod

lemma par_chi : par.chi = 1 := by
  rw [par, qbarHodgeGauge, MumfordTate.chi_hodgeGauge]; simp

lemma par'_sq : par' g * par' g = 1 :=
  calc
    _ = g * (par * par) * g⁻¹ := by unfold par'; group
    _ = _ := by rw [par_sq]; group

variable [NTateTheory]

omit [ZetaDeck] [NTateTheory] in
lemma Silent.chi (h : Silent g) : g.chi = 1 := by
  have he : nTate.T g = 1 := h ⟨_, .tate⟩
  have hχ : (gl1 (nTate.T g) : ℂ) = g.chi⁻¹ := GSys.tate_gl1 ..
  rwa [he, map_one, Units.val_one, eq_comm, inv_eq_one] at hχ

omit [ZetaDeck] in
lemma test_nsys (v : RegPathTest.Obj) : IsNoriSys v.sys :=
  RegPathTest.le_isNoriSys _ _ _ _ (.of v.prop)

omit [ZetaDeck] in
lemma Silent.change_par (h : Silent g) (v : RegPathTest.Obj) :
    v.sys.T (par' g) = v.sys.T par := by
  have hv := test_nsys v
  rw [par', hv.T_mul, hv.T_mul, hv.T_inv, h v, inv_one, one_mul, mul_one]

lemma Silent.chi_par (h : Silent g) : (par' g).chi = 1 := by
  have he : nTate.T (par' g) = nTate.T par := h.change_par ⟨_,.tate⟩
  have hχ (i) : (gl1 (nTate.T i) : ℂ) = i.chi⁻¹ := GSys.tate_gl1 ..
  rw [← inv_eq_one, ← hχ, he, hχ, par_chi, inv_one]

lemma Silent.comm (h : Silent g) : Silent (comm g) := by
  intro v
  have hv := test_nsys v
  rw [Zeta.comm, hv.T_mul, h.change_par, ← hv.T_mul, par_sq, hv.T_one]

open Curves DAgm MT

variable {M : ℕ}

lemma silent_light (PD : Segre.PathDetectsTwist) (X : Model M) (m) (hg : Silent g) :
    Light X m (resQ (comm g)) := by
  have pd := PD (par' g) par par'_sq par_sq hg.chi_par par_chi (fun U hu ha y n =>
    act_ext _ _ ((Cobar.path y y n).frames ..) (hg.change_par ⟨_,.path hu ha _ _ _⟩))
    (m+2) (by omega) _ (curve_geomY X.toCurveModel) (affine_geomY X.toCurveModel)
  intro Z t
  have s : TVert
      ((Q qbar).obj ((single (geomY X.toCurveModel)).shift (2 * (m+2) - 2)))
      ((Q qbar).obj (Tpow qbar (m+2))) ((baseChange sqmap).obj Z) := by
    have eq : 2 * ((m:ℤ)+2)-2 = top m := by unfold top mid; omega
    rw [eq]
    refine (t.map (triangulated_pairs (baseChange sqmap))).transport ?_
      (baseChanged _ (bcTpow ..)) (.refl _)
    exact ((baseChange sqmap).commShiftIso _).app _ ≪≫
      (shiftFunctor _ _).mapIso (baseChanged _ (mapSingleIso _ X.Y'))
  obtain ⟨_,_,_,s⟩ := s
  intro i x
  rw [Nat.cast_add, Nat.cast_ofNat] at pd
  let Z' := ((baseChange sqmap).obj Z)
  have mul (a b : G) : (a*b).act Z'.stripped i = a.act Z'.stripped i ∘ₗ b.act Z'.stripped i := rfl
  have hpar : (par' g).act Z'.stripped i = par.act Z'.stripped i := pd _ _ _ s i
  have hc : (comm g).act Z'.stripped i = (1 : G).act Z'.stripped i := by
    rw [comm, mul, hpar, ← mul, par_sq]
  have act : actB (comm g).toBaseGauge Z' i = LinearMap.id := by
    rw [actB, BaseGauge.actB, hc]
    exact BaseGauge.one_actB
  have hu : qbarMap.comp sqb = sQ := Subsingleton.elim ..
  apply (Z.bcB hu ℂ i).injective
  rw [resQ, bcB_actB, act]
  rfl

variable {O : Orbit} {p : Params O} (X : CycleModel p.M) (m : ℕ)

omit [NTateTheory] in
lemma path_source : RegPathTest.Generate (ASys.geom (source X m)) := by
  rw [source, twistA, geom_twistQ]
  refine RegPathTest.tensorClosed_generate.tateTwist ?_ (.of .tate) _
  let r := (single (geomY X.toCurveModel).toSFT).frames qbarMap 1
  exact RegPathTest.tensorClosed_generate.iso
    (.of (.curve (curve_geomY _) (affine_geomY _) r))
    (geom_single (curveFrame X) (X.Y.cart sqmap) r).symm

variable {X m} (k : Kit p X m)

omit [NTateTheory] in
lemma V_par : k.V.T (resQ par) = -1 := by
  rw [par, ArDeck.res]
  change (arH k.V).T _ = _
  have e := k.quotient.W.pureWeight (-1)
  have hw : (-1 : ℂˣ) ^ wt m = -1 := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, wt, zpow_neg, zpow_add₀ (Units.ne_zero _), zpow_mul]
    norm_num
  rw [id_eq] at e
  rw [k.sys, e, hw]
  exact Units.ext (by simp)

variable [NGaugeJumps] [RSys.GenerationByKernel.{1}]

lemma path_iff {Y : AQ a} (h : ar Y) :
    RegPathTest.Generate Y.geom ↔ ∀ g, Silent g → Y.T (resQ g) = 1 :=
  (IsArNori.geom h).generate_iff (fun _ _ _ _ hv => test_nsys ⟨_,hv⟩)

lemma V_silent (h : Silent g) : k.V.T (resQ g) = 1 := by
  refine (path_iff k.one.ar).mp ?_ g h
  exact .subquotient (path_source X m)
    ((RSys.Subquotient.of_epi k.hom k.quotient.surj).restrict bot_le resQ)

section
variable [KunB] [BettiDescent] [Bottom] [Reflection] [DAK.TwistCancel]

lemma path_reg (PD : Segre.PathDetectsTwist) :
    RegPathTest.Generate (ASys.geom k.reg.extension) := by
  refine (path_iff k.ar_reg).mpr fun g hg =>
    k.reg.extension_trivial_of_commute (V_silent k hg) (V_par k) ?_
  have hz := k.quiet_reg (silent_light PD X.toModel m hg)
    ((Gauge.res_chi _ _).trans hg.comm.chi) (V_silent k hg.comm)
  unfold Commute SemiconjBy
  rw [← k.ar_reg.T_mul, ← k.ar_reg.T_mul, ← map_mul, ← map_mul,
    show g * par = comm g * (par * g) by
      rw [comm, par', mul_assoc _ par, ← mul_assoc par, par_sq,
        one_mul, mul_assoc _ g⁻¹, inv_mul_cancel, mul_one],
    map_mul, k.ar_reg.T_mul, hz, one_mul]

end

variable (X m)

omit [RSys.GenerationByKernel.{1}] in
lemma one_source [CurveOne] : ArOne (source X m) := by
  refine ArOne.twist ⟨(curveFrame X).isArNori_aSys _, ?_⟩ _
  have := affine_geomY X.toCurveModel
  have : IsQuasiProjective (geomY X.toCurveModel).π := IsQuasiProjective.of_affine _
  let r := (single (geomY X.toCurveModel).toSFT).frames qbarMap 1
  exact tensorClosed_nOne.iso
    (.dual (CurveOne.single_curve (curve_geomY _) r))
    (geom_single (curveFrame X) (X.Y.cart sqmap) r).symm

omit [RSys.GenerationByKernel.{1}] in
lemma kit_exists [LowDegree] [Reflection] [CurveOne]
    (gen : Generated) (q : OpenQuotient p m X.toCurveModel (curveFrame X)) :
    Nonempty (Kit p X m) := by
  have s := one_source X m
  have h : (arH (source X m)).IsHom q.V q.pi := by
    rw [source, twistA, arH_twistQ, aSys_arH]
    exact q.hom
  obtain ⟨V,e,arV,oneV,f⟩ := lift_quotient s.ar s.one h q.surj
  obtain ⟨z,hz,g⟩ := LowDegree.exists_z X.toModel m p.D
  obtain ⟨c⟩ := cable_exists X.kummer gen
  exact ⟨⟨q,V,⟨arV,oneV⟩,e,f,c,z,hz,low_of_plain _ _ _ _ g⟩⟩

public theorem assemblyStepExamples [KunB] [BettiDescent] [Bottom] [Reflection]
    [DAK.TwistCancel] [OpenProjection] [LowDegree] [CycleModels] [CurveOne]
    (gen : Generated) (PD : Segre.PathDetectsTwist) :
    Examples := by
  intro O m
  obtain ⟨p,h⟩ := OpenProjection.exists_openQuotient O m
  obtain ⟨X⟩ := CycleModels.exists_cycleModel p.M p.hM
  obtain ⟨q⟩ := h X.toCurveModel _ (curveFrame X)
  obtain ⟨k⟩ := kit_exists X m gen q
  exact k.example_of_path (path_reg k PD)
end OAI.NumberTheory.Transcendence.MixedTate.Zeta
