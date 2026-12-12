module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.BarycentricAverages
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampOrder
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedBounds

/-!
# Uniform speeds after clamping (*Arithmetic estimates*)

Also basic H inequalities from the vector laws.
Proves CurtainClaim step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Vec

/-- Common inputs in the kinetic part of SweepEstimates. -/
class Kinetic : Prop where
  pads : StateLaws
  speedLaw : Speed
  moreSpeed : MoreSpeed
  meter : Meter
  laws : Laws
  diamonds : Diamonds

namespace Kinetic

attribute [scoped instance] pads speedLaw moreSpeed meter laws diamonds

end Kinetic

open scoped Kinetic

theorem kinetic_holds : StateLaws → Speed → MoreSpeed → Meter → Laws → Diamonds → Kinetic :=
  fun a b c d e f => ⟨a,b,c,d,e,f⟩

/-! ## Cool outputs -/

/-- Shear rate exponent constant. -/
def load (C : ℝ) := |C - mirror C| + 400

/-- Product rate exponent constant. -/
def familyLoad (C : ℝ) (n : ℕ) := load C + (n:ℝ)^2

lemma load_nonneg (C : ℝ) : 0 ≤ load C := by unfold load; positivity

private lemma exp_load {k : ℝ} (hk : 1 ≤ k) (C : ℝ) :
    100 ≤ Real.exp (load C * k) := by
  have : 400 ≤ load C := by unfold load; linarith [abs_nonneg (C - mirror C)]
  exact le_trans (by nlinarith) (Real.add_one_le_exp _)

namespace Sphagnum

-- General clamp inputs; from SweepEstimates.Sphagnum via Race.
def mass (C : ℝ) := max (C - mirror C + 64) 100

lemma cost {k C : ℝ} (hk : 1 ≤ k) :
    Real.exp (mass C * k) + Real.exp (mass C * k) ≤ Real.exp ((mass C + 1) * k) := by
  rw [add_mul, one_mul, Real.exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp k]) (Real.exp_pos _).le

variable [StateLaws] [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]

lemma cascade [TollClaim] (C : ℝ) {k : ℝ} (hk : 1 ≤ k) :
    let K := Real.exp (mass C * k)
    let L := stop A k C
    let U := stop A k (mirror C)
    (∀ x y : Pod A, ShearBound (clamp k C x) (clamp k C y) (K + K)) ∧
     ∀ x : Pod A, ShearBound (x.highOut L) U K := by
  intro K L U
  have pos : 0 ≤ k := by linarith
  have big : 100 ≤ mass C := le_max_right ..
  have base : ShearBound L U K :=
    shear_mono (TollClaim.relative hk C (mirror C)).2
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) pos))
  have self : ShearBound U U K := by
    apply shear_mono (TollClaim.relative hk (mirror C) (mirror C)).2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) pos)

  have unit : loss false = 1 := rfl
  have stage (x : Pod A) : ShearBound (x.highOut L) U K := by
    simpa only [unit, one_mul] using! (shear_out x L U false).right base
  refine ⟨?_, stage⟩
  intro x y
  have target : ShearBound (clamp k C x) U (K + K) := by
    simpa only [unit, one_mul] using!
      (shear_out (x.highOut L) U U false).sum (stage x) self
  simpa only [unit, one_mul] using!
    (shear_in (y.highOut L) U (clamp k C x) false).right target

end Sphagnum

section

variable [Digit] [Kinetic]
variable {A : Arena} [A.FlagInterpolation] [A.Fold] {k C : ℝ}

lemma stop_dialBound (hk : 1 ≤ k) :
    DilationSpeedBound (stop A k C) (32 / Real.sqrt k) :=
  ⟨by positivity, fun s => by
    simpa only [StateSpace.dial_zero, sub_zero] using stop_slow (A := A) (C := C) hk s 0⟩

lemma stop_shear_self (hk : 1 ≤ k) :
    ShearBound (stop A k C) (stop A k C) 64 := by
  have bd := MoreSpeed.atA.shear_self (A := A) stop_maxwell (stop_dialBound (C := C) hk)
  apply MoreSpeed.atA.shear_mono bd
  have h : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith

omit [Digit] in
theorem toll : TollClaim where
  cost hk _C _ hs := by
    refine ⟨defect_stop hk hs, fun x y => ?_⟩
    unfold clamp
    refine le_trans (le_self_add.trans (StateSpace.Ds_out hs ..)) ?_
    exact add_le_add (le_add_self.trans (StateSpace.Ds_out hs ..)) le_rfl
  relative {_ A _ _ k} hk C D := by
    have hs : ShearBound (stop A k C) (stop A k D) (Real.exp ((C - D) * k) * 64) := by
      have h := MoreSpeed.atA.shear_dial (stop_shear_self (A := A) (C := D) hk) ((C - D) * k) 0
      simpa only [StateSpace.dial_zero, sub_zero, stop, roll_dial] using h
    refine ⟨roll_dial .., MoreSpeed.atA.shear_mono hs ?_⟩
    rw [add_mul, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (64 * k)]

/-- Triangular estimate through the two stops. -/
lemma Clamped.shear {x y : Pod A} (hx : Clamped k C x) (hy : Clamped k C y)
    (hk : 1 ≤ k) :
    ShearBound x y (Real.exp (load C * k)) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have := toll
  apply MoreSpeed.atA.shear_mono ((Sphagnum.cascade C hk).1 x y)
  refine (Sphagnum.cost hk).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))
  unfold Sphagnum.mass load
  rw [← le_sub_iff_add_le, max_le_iff]
  constructor <;> linarith [le_abs_self (C - mirror C), abs_nonneg (C - mirror C)]

/-- Rate also used after slicing. -/
lemma product_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (hk : 1 ≤ k) {t : Therm} (ht : t.width ≤ 1)
    {x : ι → ComplexState A t Unit} (mx : ∀ i, (x i).Maxwell) (loc : ∀ i, (x i).Localized)
    (sh : ∀ i j, ShearBound (x i) (x j) (Real.exp (load C * k))) :
    OrbitBound (StateSpace.cfamily x) (Real.exp (familyLoad C (Fintype.card ι) * k)) := by
  have bd (i) : DilationSpeedBound (x i) (Real.exp (load C * k)) := by
    refine ⟨by positivity, fun s => ?_⟩
    apply ((Speed.atA.local_dial (mx i) (loc i)).2 s).trans
    gcongr
    linarith [exp_load hk C]
  apply MoreSpeed.atA.orbitMono
    (Speed.atA.family_of x (Real.exp_pos _).le mx bd (fun i j _ => sh i j))
  rw [familyLoad, add_mul, Real.exp_add, mul_comm (Real.exp (load C * k))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith [sq_nonneg (Fintype.card ι : ℝ)]

lemma product_cool {ι : Type} [Fintype ι] [DecidableEq ι]
    (hk : 1 ≤ k)
    {x : ι → Pod A} (hx : ∀ i, Clamped k C (x i)) :
    OrbitBound (StateSpace.cfamily x) (Real.exp (familyLoad C (Fintype.card ι) * k)) :=
  product_bound hk (by simp [Therm.unit, Therm.width]) (fun i => (hx i).maxwell)
    (fun i => (hx i).localized hk) (fun i j => (hx i).shear (hx j) hk)

lemma Clamped.edge {x y : Pod A} (hx : Clamped k C x) (hy : Clamped k C y)
    (hk : 1 ≤ k) : Edge x y :=
  ⟨hx.maxwell, hy.maxwell, _, product_cool (C := C) hk (x := pick x y)
    (by rintro (_ | _); exact hx; exact hy)⟩

lemma diag_edge {t : Therm} {x : ComplexState A t Unit} (hx : x.Maxwell)
    {B : ℝ} (h : DilationSpeedBound x B) : Edge x x :=
  ⟨hx, hx, _, Speed.atA.pair_self hx h⟩

variable [A.Spry]

lemma Clamped.arc {x y : Pod A} (hx : Clamped k C x) (hy : Clamped k C y)
    (hk : 1 ≤ k) : Arc x y :=
  Meter.formulas.arc_of (hx.edge hy hk)

variable {P : PairGauge} (hP : Matches P)
include hP

lemma H_high {t : Therm} {x y u v : ComplexState A t Unit} (hx : Arc x y) (hu : Arc u v) :
    P.H (x.highOut u) (y.highOut v) ≤ P.H x y + P.H u v :=
  le_trans (le_add_of_nonneg_left ((Meter.atA hP).nonneg
    (Laws.domains.arc.compare hx hu false).1)) ((Laws.atA hP).compare hx hu false)

lemma H_low {t : Therm} {x y u v : ComplexState A t Unit} (hx : Arc x y) (hu : Arc u v) :
    P.H (x.lowOut u) (y.lowOut v) ≤ P.H x y + P.H u v :=
  le_trans (le_add_of_nonneg_right ((Meter.atA hP).nonneg
    (Laws.domains.arc.compare hx hu false).2)) ((Laws.atA hP).compare hx hu false)

lemma H_stop (hk : 1 ≤ k) :
    P.H (stop A k C) (stop A k C) ≤ 2048 / k := by
  have h := stop_dialBound (A := A) (C := C) hk
  rw [PairGauge.H, (Diamonds.atA hP).diagonal stop_maxwell (Speed.atA.bound_ne_top h)]
  calc
    _ ≤ (1 + 1)^2 * (32 / Real.sqrt k)^2 / 2 := by
      gcongr
      exact Speed.atA.speed_le h
    _ = _ := by rw [div_pow, Real.sq_sqrt (by linarith)]; ring

lemma H_clamp (hk : 1 ≤ k) {x y : Pod A} (hx : Arc x y) :
    P.H (clamp k C x) (clamp k C y) ≤ P.H x y + error / (2 * k) := by
  have st (D : ℝ) : Arc (stop A k D) (stop A k D) :=
    Meter.formulas.arc_of (diag_edge stop_maxwell (stop_dialBound hk))
  have lo := H_high hP hx (st C)
  apply (H_low hP (Laws.domains.arc.compare hx (st C) false).2 (st (mirror C))).trans
  apply (add_le_add (lo.trans (add_le_add le_rfl (H_stop hP hk))) (H_stop hP hk)).trans
  rw [add_assoc, ← add_div, ← div_div]
  have pos : 0 < k := by linarith
  gcongr
  norm_num [error]

end

theorem clampedSpeeds_holds : Kinetic → CurtainClaim := by
  intro _
  exact {
    meter := Meter.canonical
    curtains := fun hP => fun hk _ => {
      inputs := fun ha hb => ⟨ha.edge hb hk, ha.arc hb hk⟩
      expense := H_clamp hP hk
    }
    stopSpeed := fun hk _ => (Speed.atA.dial_iff (by positivity)).mp (stop_dialBound hk)
    products := fun C => ⟨familyLoad C, fun hk => fun _ => product_cool hk⟩
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
