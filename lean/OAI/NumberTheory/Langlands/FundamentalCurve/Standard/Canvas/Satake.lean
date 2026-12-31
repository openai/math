module

public import OAI.NumberTheory.Langlands.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Reading
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Twist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Continuity

/-!
# Satake reconstruction on harmonic sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace Canvas

open Analysis.Langlands

open Songbook Shape _root_.Filter Topology
variable {C : Canvas k} {i j l : Timed}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (H₀ : Harmonic C.K)
abbrev sound (H₀ : Harmonic C.K) : C.G.Z → H₀ →L[ℂ] H₀ :=
  H₀.pull

variable {U : C.Scorebook} {L : C.Card}

omit [Points k] in
theorem phrasing : Phrasing (C := C) (sound H₀) where
  one x := by rw [sound,← H₀.grade_one_pull, inv_one,map_one]; rfl
  mul z w x := by
    simp only [sound, ← H₀.grade_one_pull,mul_inv_rev,map_mul]
    rfl
omit [Points k] in
theorem joint : Continuous (fun x : C.G.Z × H₀ => sound H₀ x.1 x.2) := by
  have c : Continuous (fun x : C.G.Z × H₀ => H₀.ρ x.1⁻¹ x.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun z => (AddMonoidHomClass.isometry_of_norm (H₀.ρ z⁻¹) (H₀.unitary _)).lipschitzWith)
      (fun v => (H₀.continuous_ρ v).comp continuous_inv)
  refine Continuous.smul (f := fun x : C.G.Z × H₀ => (Real.exp (x.1.1.toAdd / 2) : ℂ)) ?_ c
  have : Continuous (fun x : C.G.Z × H₀ => x.1.1.toAdd) := continuous_fst.fst
  fun_prop

section
variable {A : OpenSubgroup C.K} (E : HilbRep (Zed A)) [FiniteDimensional ℂ E]
  (b : OrthonormalBasis ι ℂ E)

variable {a : C.Here A i}

/-- The linearized coefficient corresponds to E in these coordinates. -/
def CoeffFor (V : TimedVerse a ι) : Prop :=
  ∀ z, (pulse V z).val = E.mat b z

def eframe : FrameRep (Zed A) ι :=
  let m : Zed A →* Matrix ι ι ℂ := ⟨⟨E.mat b,E.mat_one b⟩,E.mat_mul b⟩
  have c : Continuous m := continuous_matrix fun i j => by
    change Continuous fun z => E.mat b z i j
    simp_rw [HilbRep.mat, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
    exact (PiLp.continuous_apply _ _ i).comp
      (b.repr.continuous.comp (E.continuous_ρ _))
  ⟨m.toHomUnits,Units.continuous_iff.mpr ⟨c,c.comp continuous_inv⟩⟩

omit [Points k] [FiniteDimensional ℂ E] in
theorem exists_coeff_iff {S : Cof} (hi : i.obj = right S) (a : C.Here A i) :
    (∃ V : TimedVerse a ι, CoeffFor E b V) ↔
      C.Kills (E.ρ.toHomUnits.comp (MonoidHom.inr _ _)) S := by
  let φ := eframe E b
  have cc : Continuous (φ.toMonoidHom.comp (.inr _ _)) :=
    φ.continuous.comp (continuous_const.prodMk continuous_id)
  have ca : C.Has A (right S) := hi ▸ a
  have hh := pulse_has_iff a φ.toMonoidHom
  have ex (V : TimedVerse a ι) : CoeffFor E b V ↔ pulse V = φ.toMonoidHom :=
    ⟨fun h => MonoidHom.ext (fun z => Units.ext (h z)), fun h z => by rw [h]; rfl⟩
  simp_rw [ex]
  rw [hh, hi, C.appears_right_iff _ ca, and_iff_right cc]

  unfold Kills
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [Units.ext_iff, Units.ext_iff]
  change E.mat b (1,x) = 1 ↔ E.ρ (1,x) = 1
  rw [← E.mat_one b]
  rw [HilbRep.mat,HilbRep.mat,(LinearMap.toMatrix b.toBasis b.toBasis).injective.eq_iff,map_one]
  exact ContinuousLinearMap.coe_injective.eq_iff

variable [Fintype (Leaves A)] [DecidableEq (Leaves A)] (D : Audition U L (sound H₀))

include D in
theorem field_flow (V : TimedVerse a ι) (h : CoeffFor E b V) :
    ∃ e : (H₀.flow 1 A E) ≃ₗ[ℂ] FieldSections U L V.noTime,
      ∀ t x, e ((H₀.flow 1 A E).ρ t x) = runField U L V t (e x) := by
  obtain ⟨e,_,he⟩ := H₀.exists_flow_knot A E b _ _ (fun _ => rfl) h
  let e' : _ ≃ₗ[ℂ] FieldTones (sound H₀) (verseRep V.noTime) := e.toLinearEquiv
  let f := D.fieldForms (phrasing H₀) V.noTime
  refine ⟨e'.trans f.symm, fun t x => f.injective (Subtype.ext ?_)⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  unfold f
  rw [D.timeField, LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  specialize he (t,1) x

  rw [show ((t,1)⁻¹ : Zed A) = (t⁻¹,1) from Prod.ext rfl (inv_one),pulse_time] at he
  exact he

def measurements (U : C.Scorebook) (L : C.Card) (V : TimedVerse a ι) (t : ℝ) :
    Submodule ℂ (FieldSections U L V.noTime) where
  carrier := {x | ∀ z, runField U L V z x = timeExp (1/2 + Complex.I * t) z • x}
  zero_mem' _ := by rw [map_zero,smul_zero]
  add_mem' h g z := by rw [map_add,h z,g z,smul_add]
  smul_mem' _ _ h z := by rw [map_smul,h z,smul_comm]
def measurement (U : C.Scorebook) (L : C.Card) (V : TimedVerse a ι) t :=
  Module.finrank ℂ (measurements U L V t)

include D in
theorem measurement_eq (V : TimedVerse a ι) (h : CoeffFor E b V) :
    measurement U L V = fun t : ℝ => Module.finrank ℂ
      ((H₀.flow 1 A E).exponent (1/2 + Complex.I * t)) := by
  funext t
  obtain ⟨e,he⟩ := field_flow H₀ E b D V h
  have he' x : x ∈ (H₀.flow 1 A E).exponent (1/2 + Complex.I * t) ↔
      e x ∈ measurements U L V t :=
    forall_congr' fun z => by rw [← e.injective.eq_iff,he,map_smul]
  have hsub : (H₀.flow 1 A E).exponent (1/2 + Complex.I * t) =
      (measurements U L V t).comap e.toLinearMap := Submodule.ext he'
  rw [hsub]
  exact LinearEquiv.finrank_eq (e.ofSubmodule' _).symm

end

variable [GalCompact C.K] {F : Type} [Field F] [NumberField F] {η : ClosureHom ℚ F}
variable (v : FinPlace F) (E : HilbRep (ZF C.K η)) [FiniteDimensional ℂ E]
  (b : OrthonormalBasis ι ℂ E)

def pointSign : (KF C.K η) →ₜ* ℂ :=
  (Reading.sign v).comp ((ZF.gal C.K η).comp (.inr _ _))

variable {a : C.Here (KF C.K η) i} {b₂ : C.Here (KF C.K η) j} (d : ok j.obj i.obj)
  (V : TimedVerse a ι) (R : TimedVerse b₂ Unit)

omit [Points k] [FiniteDimensional ℂ E] in
theorem twist_coeff (h : CoeffFor E b V) (r : SignLine R (pointSign v)) :
    CoeffFor (Reading.twist E v) b (twisted (earlier V d b₂) R) := by
  intro z
  rw [twisted_pulse, earlier_pulse, h, r.pitch]
  change Reading.sign v (ZF.gal C.K η z) •
    LinearMap.toMatrix b.toBasis b.toBasis (E.ρ z).toLinearMap =
    LinearMap.toMatrix b.toBasis b.toBasis
      (Reading.sign v (ZF.gal C.K η z) • (E.ρ z).toLinearMap)
  rw [map_smul]

variable [Stabilizers C.K] (w : C.World)
include w

omit [Points k] [FiniteDimensional ℂ E] in
/-- Stage availability criterion in this form of coefficient coordinates. -/
theorem exists_coeff {S : Cof} (hi : i.obj = right S) (a : C.Here (KF C.K η) i) :
    (∃ V : TimedVerse a ι, CoeffFor E b V) ↔
      ∀ u : FinPlace F, u.p ∈ S.val → goodAt C.K η u {g | E.ρ (1,g) = 1} := by
  rw [exists_coeff_iff E b hi,w.kills_iff]
  have e : (((E.ρ.toHomUnits).comp (.inr _ _)).ker : Set (KF C.K η)) = {g | E.ρ (1,g) = 1} :=
    Set.ext fun g => ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  rw [e]

variable [Fintype (Leaves (KF C.K η))] [DecidableEq (Leaves (KF C.K η))]
  [Reading.Law H₀] (D : Audition U L (sound H₀))
include D

/-- Satake reconstruction. `E` is coefficient, i.e. dual row.
Eigenvalue measurements on harmonic sections and their sign twists. -/
theorem satake {S : Cof} (hi : i.obj = right S)
    (h : CoeffFor E b V) (hu : E.Unitary) (hv : v.p ∈ S.val)
    (r : SignLine R (pointSign v)) {z} (hz : z ∈ frobs C.K η v) :
    Reading.decode v (measurement U L V)
      (measurement U L (twisted (earlier V d b₂) R)) =
        (E.ρ z⁻¹).toLinearMap.charpoly.roots := by
  rw [measurement_eq H₀ E b D V h,
    measurement_eq H₀ _ _ D _ (twist_coeff v E b d V R h r)]
  exact Reading.decodes H₀ E v hu
    ((exists_coeff E b w hi a).mp ⟨V,h⟩ v hv) hz

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
