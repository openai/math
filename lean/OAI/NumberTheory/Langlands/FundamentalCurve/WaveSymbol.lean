module

public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.PicardTrace
public import OAI.NumberTheory.Langlands.Damping
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.HeckeUnitary
public import OAI.NumberTheory.Langlands.LocalSide

import OAI.Analysis.Langlands.Punctured
import OAI.NumberTheory.Langlands.PicardUniqueness
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.ClassBorel
import OAI.NumberTheory.Langlands.MulHaarFinite
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.LocalKernelBasic
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.DegreeOne

/-!
# Punctured Picard formula

From trace equality against unitary characters. To avoid density in a
smooth-test topology, use only fourth differences in the characters.
On the measure side all the probes are now honestly integrable;
their integrals uniquely determine the off-one measure.
-/

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Analysis.Langlands MeasureTheory.Langlands
open Langlands.GlobalLanglandsGroup Langlands.Damping _root_.MeasureTheory

section Wave
open Langlands.TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

private lemma cyl_circle (χ : TimeGroup G →ₜ* Circle) :
    CylSmooth (fun x => (χ x : ℂ)) := by
  let f : TimeGroup G →ₜ* ℂ := {
    toFun := fun x => χ x
    continuous_toFun := continuous_subtype_val.comp (map_continuous χ)
    map_one' := by simp
    map_mul' := by intros; simp }
  have hu : ∀ x, ‖f x‖ = 1 := fun x => Circle.norm_coe _
  let U := URep.Class.line f hu
  have : (fun x => (χ x : ℂ)) = U.char :=
    funext fun x => (URep.Class.char_line f hu x).symm
  rw [this]
  exact U.urep.cylSmooth_char

variable [MeasurableSpace G]

private lemma wave_symbol {μ : Measure (TimeGroup G)} {L : (TimeGroup G → ℂ) → ℂ}
    (h : Wave.Basic L μ) {g : TimeGroup G → ℂ} (hg : CylTest g) :
    Symbol μ g (fun χ => L (fun x => g x * χ x)) 4 := by
  have sub : ∀ {a b : TimeGroup G → ℂ}, CylTest a → CylTest b →
      CylTest (a - b) ∧ L (a - b) = L a - L b := by
    intro a b ha hb
    refine ⟨ha.sub hb, (eq_sub_iff_add_eq).mpr ?_⟩
    rw [← h.add (ha.sub hb) hb, sub_add_cancel]
  intro χ ψ
  rw [(diff_probe g CylTest L sub (fun η => hg.mul_right (cyl_circle η)) χ 4 ψ).2]
  let a : TimeGroup G → ℂ := fun x => (χ x : ℂ) - 1
  let b : TimeGroup G → ℂ := (fun x => g x * ψ x) * a * a
  have ha : CylSmooth a := (cyl_circle χ).sub (cylSmooth_const _)
  have hb : CylTest b :=
    ((hg.mul_right (cyl_circle ψ)).mul_right ha).mul_right ha
  have va : a 1 = 0 := by simp [a]
  have vb : b 1 = 0 := by simp [b,va]
  have : probe g χ 4 ψ = b * a * a := by
    funext x
    simp [probe,b,a]
    ring
  rw [this]
  exact ⟨h.integrable_prod (hb.mul_right ha) ha (by simp [vb]) va,
    (h.eq_integral_prod hb ha ha vb va va).symm⟩

end Wave

open scoped ContDiff

/-- Classical-side symbol input. -/
@[expose] public def KernelSymbol (F : Type) [Field F] [NumberField F] : Prop :=
  classicalKernel F {1} = 0 ∧
  ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
    Symbol (classicalKernel F) (fun x => g (IdeleClass.time F x).toAdd)
      (fun χ => (HeckeChar.euler (PontryaginDual.toUnits χ)).trace g) 2

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
  [MeasurableSpace K] [BorelSpace K] [Wave K] [Picard K] [PicardTrace K]

public theorem wave_of_symbol
    (hc : ∀ (F : Type) [Field F] [NumberField F], KernelSymbol F)
    (basic : ∀ H : OpenSubgroup K, Wave.Basic (Wave.Lsub H) (Wave.omegaSub H)) :
    PicardWave K := by
  classical
  let := PicardInputs.proved
  constructor
  intro F _ _ ι
  have : PolishSpace (IdeleClass F) := polishSpace_group _
  let p := picard K ι
  let t (x : IdeleClass F) := (IdeleClass.time F x).toAdd
  have ct : Continuous t := map_continuous (IdeleClass.time F)
  refine ext_fourth ?_ (mapOffOne_one _ _) (hc F).1 ct ?_
  · intro x y h
    by_contra! e
    exact h (PicardInputs.separates x y e)
  intro χ ψ g hg kh
  let D : (IdeleClass F →ₜ* Circle) → ℂ :=
    fun χ => (HeckeChar.euler (PontryaginDual.toUnits χ)).trace g
  let m := Wave.omegaSub (KF K ι)
  let L := Wave.Lsub (KF K ι)
  let E : (ZF K ι →ₜ* Circle) → ℂ := fun η => L (fun z => g z.1.toAdd * η z)
  have hw : Symbol (mapOffOne p m) (g ∘ t) D 4 := by
    have : D = fun η => E (η.comp p) := by
      funext η
      exact (PicardTrace.trace ι (PontryaginDual.toUnits η)
        (PontryaginDual.isUnitary_toUnits η) hg kh).symm
    rw [this]
    apply Symbol.puncture (by decide)
    rw [mapOrZero_eq_map (show AEMeasurable p m from by fun_prop)]
    apply Symbol.map p (hg.continuous.comp ct)
    have : (g ∘ t) ∘ p = fun z => g z.1.toAdd :=
      funext fun z => congrArg (fun x : Multiplicative ℝ => g x.toAdd) (Picard.time ι z)
    rw [this]
    exact wave_symbol (basic _) (TimeGroup.cylTest_of_time hg kh)
  obtain ⟨i,e⟩ := hw χ ψ
  obtain ⟨j,d⟩ := ((hc F).2 g hg kh).higher (m := 4) (by decide) χ ψ
  exact ⟨i,j,e.trans d.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve

/-!
# Classical kernel symbol

From the two local calculations, nonarchimedean and archimedean.
Each individual character probe (positive order) actually sees
only finitely many of the summands.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open _root_.MeasureTheory _root_.Filter Langlands.Damping Langlands.LocalChar
variable {F : Type} [Field F] [NumberField F]

private lemma single_eq {v : Place F} (x : v.Compˣ)
    (h : IdeleClass.single v x = 1) : x = 1 := by
  obtain ⟨a,e⟩ := (IdeleClass.mk_eq_one (Idele.single v x)).mp h
  obtain ⟨w,hw⟩ := exists_ne v
  have eq : Idele.principal F a w = 1 := e ▸ Idele.single_of_ne hw x
  have : a = 1 := by
    apply Units.ext
    apply (algebraMap F w.Comp).injective
    simpa using congrArg Units.val eq
  subst a
  rw [map_one] at e
  simpa using congrArg (Idele.eval v) e.symm

private lemma vanish (χ : IdeleClass F →ₜ* Circle) {h : ℝ → ℂ} (hh : HasCompactSupport h) :
    ∀ᶠ v in cofinite, ∀ x,
      h (IdeleClass.time F (IdeleClass.single v x)).toAdd ≠ 0 → χ (IdeleClass.single v x) = 1 := by
  obtain ⟨c,hc⟩ := (hh.image continuous_abs).bddAbove
  rw [Place.eventually_iff_finite]
  have : ∀ᶠ v : FinPlace F in cofinite, max c 0 < Real.log v.q :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)).eventually
        (eventually_gt_atTop _)
  filter_upwards [this, eventually_character_time χ] with v big e x hx
  suffices localTime v.Comp x = 1 by
    simpa using e x 1 (this.trans (map_one _).symm)
  apply Multiplicative.toAdd.injective
  rw [IdeleClass.time_single] at hx
  have b := hc (Set.mem_image_of_mem _ (subset_tsupport h hx))
  rw [localTime_na,v.resCard_comp] at b ⊢
  by_cases z : ordInt x.val = 0
  · simp [z]
  rw [abs_mul, abs_of_pos ((le_max_right _ _).trans_lt big)] at b
  have : (1 : ℝ) ≤ |(ordInt x.val : ℝ)| := by
    exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr z))
  exact ((not_lt_of_ge b) (lt_of_lt_of_le ((le_max_left _ _).trans_lt big)
    (le_mul_of_one_le_left ((le_max_right _ _).trans_lt big).le this))).elim

public theorem kernel_of_local
    (k : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K],
      KernelCalculus K) : KernelSymbol F := by
  constructor
  · rw [classicalKernel, Measure.sum_apply _ (measurableSet_singleton _)]
    apply ENNReal.tsum_eq_zero.mpr
    intro v
    rw [Measure.map_apply (map_continuous (IdeleClass.single v)).measurable
      (measurableSet_singleton _)]
    exact measure_mono_null (fun _ hx => single_eq _ hx) (finiteOffOne_localKernel v.Comp).zero
  intro h hs hh
  let g x := h (IdeleClass.time F x).toAdd
  have cg : Continuous g := hs.continuous.comp (map_continuous (IdeleClass.time F))
  refine Symbol.sum (g := g) (d := fun v χ =>
    herm (halfLocal v (HeckeChar.localComponent (PontryaginDual.toUnits χ) v)) h)
      (by decide) ?_ ?_ _ (fun χ => HeckeChar.herm_sum _ hh)
  · intro v
    have loc : KernelRule v.Comp 2 (halfLocal v) := by
      cases v with
      | finite v =>
        intro _ hs hh
        exact ((k v.Comp).finite _ hs hh).higher (by decide)
      | infinite v => exact (k v.toPlace.Comp).infinite
    have : g ∘ (IdeleClass.single v) = fun x => h (localTime v.Comp x).toAdd := by
      funext x; simp [g]
    exact Symbol.map (IdeleClass.single v) cg (D := fun η =>
      herm (halfLocal v (PontryaginDual.toUnits η)) h) (this.symm ▸ loc h hs hh)
  · intro χ ψ
    filter_upwards [vanish χ hh] with v hv
    apply (ae_map_iff (map_continuous (IdeleClass.single v)).measurable.aemeasurable
      (measurableSet_eq_fun (continuous_probe cg χ 2 ψ).measurable measurable_const)).mpr
    apply ae_of_all
    intro x
    change _ = (0 : ℂ)
    by_cases e : g (IdeleClass.single v x) = 0
    · simp [probe,e]
    simp [probe,hv x e]

end OAI.NumberTheory.Langlands.FundamentalCurve

/-! ## Two side conditions for the statements -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Langlands.TimeGroup Langlands.GlobalLanglandsGroup
open scoped ContDiff
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
  {F : Type} [Field F] [NumberField F]

public theorem picard_test (ι : ClosureHom ℚ F)
    (χ : HeckeChar F) (hu : χ.IsUnitary) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (kh : HasCompactSupport g) :
    CylTest (fun z => g z.1.toAdd * (χ (picard K ι z) : ℂ)) :=
  (cylTest_of_time hg kh).mul_right
    (cyl_circle ((hu.toDual : IdeleClass F →ₜ* Circle).comp (picard K ι)))

public theorem picard_mass [Picard K] [MeasurableSpace K] [BorelSpace K]
    [Wave K] (ι : ClosureHom ℚ F)
    (basic : Wave.Basic (Wave.Lsub (KF K ι)) (Wave.omegaSub (KF K ι))) :
    FiniteOffOne (mapOffOne (picard K ι) (Wave.omegaSub (KF K ι))) := by
  have hp : IsProperMap (picard K ι) := by
    have eq : (IdeleClass.time F) ∘ (picard K ι) = Prod.fst :=
      funext (Picard.time ι)
    refine isProperMap_of_comp_of_t2 (map_continuous (picard K ι))
      (map_continuous (IdeleClass.time F)) ?_
    rw [eq]; exact isProperMap_fst_of_compactSpace
  exact basic.finite.push hp (map_one _)

open _root_.MeasureTheory

public theorem picard_set_formula [MeasurableSpace K] [BorelSpace K]
    [Wave K] [PicardWave K] (ι : ClosureHom ℚ F)
    {S : Set (IdeleClass F)} (h : MeasurableSet S) :
    (Wave.omegaSub (KF K ι)) ((picard K ι) ⁻¹' (S \ {1})) =
      ∑' v : Place F, localKernel v.Comp ((IdeleClass.single v) ⁻¹' S) := by
  trans mapOffOne (picard K ι) (Wave.omegaSub (KF K ι)) S
  · rw [mapOffOne_eq_restrict_map (map_continuous (picard K ι)).measurable.aemeasurable,
      Measure.restrict_apply h, Measure.map_apply (map_continuous (picard K ι)).measurable (h.inter (measurableSet_singleton _).compl)]
    rfl
  rw [PicardWave.kernel,
    classicalKernel, Measure.sum_apply _ h]
  exact tsum_congr fun v => Measure.map_apply (IdeleClass.single v).continuous.measurable h

end OAI.NumberTheory.Langlands.FundamentalCurve
