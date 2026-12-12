module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FourierTable
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Rates and Fourier changes for templates

The width hypothesis (`Warm`): finite rate, and the dimensions
supported on finitely many primes, away from the residue characteristic.
Thus we can use more than one radix, e.g. simultaneously binary and
quinary registers at infinity in *p-adic Schanuel*.

Rate conventions as in Conjecture.Engine with temperature measured in steps
`step` (not `eps`). Fourier gates generalize Conjecture.Template.Config.
Reuse and adaptation of those modules, including formulas.
All project
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Circuit
open Filter Topology Matrix
open scoped ComplexConjugate

variable {ι : Type}

namespace ValuationType

/-- A dimension (> 0) is allowed if not divisible by the residue
characteristic (no such constraint at infinity). -/
def Allows : ValuationType → ℕ → Prop
  | .arch, d => 0 < d
  | @ValuationType.frost _ _, d => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (d : ℂ) = 1

@[simp] lemma allows_arch (d : ℕ) : arch.Allows d ↔ 0 < d := .rfl

@[simp] lemma allows_frost [PadicSchanuel.LocalWeights.HasFullValueGroup] (box : DenseValueField) (d : ℕ) :
    (frost box).Allows d ↔ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (d : ℂ) = 1 := .rfl

variable {f : ValuationType} {d e : ℕ}

lemma Allows.pos (h : f.Allows d) : 0 < d := by
  cases f
  · exact h
  · by_contra! hh
    have : d = 0 := by omega
    simp [this] at h

lemma allows_one (f : ValuationType) : f.Allows 1 := by
  cases f <;> simp

lemma Allows.mul (h : f.Allows d) (k : f.Allows e) : f.Allows (d*e) := by
  cases f
  · exact Nat.mul_pos h k
  · rw [allows_frost] at *
    rw [Nat.cast_mul, map_mul, h, k, one_mul]

lemma Allows.pow (h : f.Allows d) (n : ℕ) : f.Allows (d^n) := by
  induction n with
  | zero => rw [pow_zero]; exact f.allows_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Allows.of_dvd (h : f.Allows d) (k : e ∣ d) : f.Allows e := by
  cases f
  · exact Nat.pos_of_dvd_of_pos k h
  · obtain ⟨a,rfl⟩ := k
    rw [allows_frost, Nat.cast_mul, map_mul] at h
    let v : AbsoluteValue ℂ ℝ := PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν
    have hbound (n : ℕ) : v (n : ℂ) ≤ 1 :=
      PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric.apply_natCast_le_one
        (map_zero_le v 1) (map_one v)
    refine le_antisymm (hbound _) ?_
    rw [← h]
    exact mul_le_of_le_one_right (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν.nonneg _) (hbound _)

/-- Allows all algebraic coefficients. -/
def Armed (f : ValuationType) : Prop := ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ f.K

lemma armed_arch : arch.Armed := fun _ _ => trivial

lemma armed_of_range_le {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (φ : Ω →+* ℂ) (h : ∀ x, φ x ∈ f.K) : f.Armed := by
  let : Algebra Ω ℂ := φ.toAlgebra
  intro z hz
  have : z ∈ algebraicClosure Ω ℂ := mem_algebraicClosure_iff.mpr (hz.tower_top _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure Ω ℂ)] at this
  obtain ⟨x,rfl⟩ := this
  exact h x

lemma allows_p [PadicSchanuel.LocalWeights.HasFullValueGroup] (box : DenseValueField) {p : ℕ} [Fact p.Prime]
    (φ : ℂ_[p] →+* ℂ) (h : ∀ x, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (φ x) = ‖x‖) (d : ℕ) :
    (frost box).Allows d ↔ p.Coprime d := by
  rw [allows_frost, ← map_natCast φ, h, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]),
    norm_algebraMap', Padic.norm_natCast_eq_one_iff]

end ValuationType

namespace Safe

variable {m : ValuedScale ι}

/-- Asymptotic rate in temperature steps. -/
def HasRate (X : Safe m) (c : ℝ) : Prop :=
  Tendsto (fun i => m.step i ^ 2 * Real.log (X.dim i)) m.U (𝓝 c)

def rate (X : Safe m) : ℝ :=
  limUnder m.U fun i => m.step i ^ 2 * Real.log (X.dim i)

/-- Register hypothesis for template theorems. -/
structure Warm (X : Safe m) : Prop where
  hasRate : X.HasRate X.rate
  smooth : ∃ L, m.fire.Allows L ∧ ∀ i, ∃ n : ℕ, Fintype.card (X i) ∣ L ^ n

variable {X Y : Safe m} {c d : ℝ}

lemma HasRate.rate (h : X.HasRate c) : X.rate = c := Tendsto.limUnder_eq h

private abbrev climate (m : ValuedScale ι) : ThermalScale ι :=
  ⟨m.U, m.step, m.step, m.step_pos, m.step_zero, fun _ => le_rfl, m.step_pos⟩

lemma HasRate.pair (h : X.HasRate c) (k : Y.HasRate d) :
    (X ◇ Y).HasRate (c+d) :=
  ThermalReg.HasRate.pair (X := X.toReg.post (climate m)) (Y := Y.toReg.post _) h k

lemma HasRate.equiv (h : X.HasRate c) (e : ∀ i, X i ≃ Y i) :
    Y.HasRate c :=
  ThermalReg.HasRate.equiv (X := X.toReg.post (climate m)) (Y := Y.toReg.post _) h e

lemma HasRate.nonneg (h : X.HasRate c) : 0 ≤ c :=
  ThermalReg.HasRate.nonneg (X := X.toReg.post (climate m)) h

lemma HasRate.warm (h : X.HasRate c) {L} (hl : m.fire.Allows L)
    (hd : ∀ i, ∃ n : ℕ, Fintype.card (X i) ∣ L ^ n) : X.Warm :=
  ⟨h.rate.symm ▸ h, L, hl, hd⟩

lemma HasRate.warm_pow (h : X.HasRate c) {L} (hl : m.fire.Allows L)
    (hd : ∀ i, ∃ n : ℕ, Fintype.card (X i) = L ^ n) : X.Warm :=
  h.warm hl fun i => (hd i).imp fun _ => dvd_of_eq

lemma hasRate_unit : (unitR : Safe m).HasRate 0 :=
  ThermalReg.hasRate_unit (w := climate m)

lemma warm_unit : (unitR : Safe m).Warm :=
  hasRate_unit.warm_pow (m.fire.allows_one) fun _ =>
    ⟨0, Fintype.card_unique (α := Unit)⟩

lemma one_le_dim' (X : Safe m) (i : ι) : 1 ≤ X.dim i :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma hasRate_of_bound (C : ℝ)
    (h : ∀ᶠ i in m.U, m.step i ^ 2 * Real.log (X.dim i) ≤ C) :
    X.HasRate X.rate := by
  apply tendsto_nhds_limUnder
  let g i := m.step i ^ 2 * Real.log (X.dim i)
  have s : Set.Icc 0 C ∈ m.U.map g :=
    h.mono fun i hi => ⟨mul_nonneg (sq_nonneg _) (Real.log_nonneg (X.one_le_dim' i)), hi⟩
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr s)
  exact ⟨x, hx⟩

lemma hasRate_pow {L : ℕ} {n : ι → ℕ}
    (hd : ∀ i, Fintype.card (X i) = L ^ n i)
    (h : Tendsto (fun i => m.step i ^ 2 * (n i : ℝ)) m.U (𝓝 c)) :
    X.HasRate (c * Real.log L) :=
  (h.mul_const _).congr fun i => by rw [mul_assoc, Frame.dim, hd, Nat.cast_pow, Real.log_pow]

lemma hasRate_zero (C : ℝ) (h : ∀ᶠ i in m.U, X.dim i ≤ C) :
    X.HasRate 0 :=
  squeeze_zero' (.of_forall fun i => mul_nonneg (sq_nonneg _) (Real.log_nonneg (X.one_le_dim' i)))
    (h.mono fun i hi => mul_le_mul_of_nonneg_left (Real.log_le_log (X.dim_pos i) hi) (sq_nonneg _))
    (by simpa using (m.step_zero.pow 2).mul_const (Real.log C))

lemma HasRate.of_le (h : X.HasRate c) (le : ∀ᶠ i in m.U, Y.dim i ≤ X.dim i) :
    Y.HasRate Y.rate := by
  apply hasRate_of_bound (c+1)
  filter_upwards [h.eventually (ge_mem_nhds (lt_add_one c)), le]
    with i hi k
  exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (Y.dim_pos i) k) (sq_nonneg _)) hi

lemma Warm.nonneg (h : X.Warm) : 0 ≤ X.rate := h.hasRate.nonneg

lemma Warm.allows (h : X.Warm) (i : ι) : m.fire.Allows (Fintype.card (X i)) := by
  obtain ⟨_, hl, hd⟩ := h.smooth
  obtain ⟨_,e⟩ := hd i
  exact (hl.pow _).of_dvd e

lemma Warm.of_dvd (h : X.Warm) (hd : ∀ i, Fintype.card (Y i) ∣ Fintype.card (X i)) :
    Y.Warm := by
  obtain ⟨_, hl, hx⟩ := h.smooth
  exact (h.hasRate.of_le (.of_forall fun i =>
    Nat.cast_le.mpr (Nat.le_of_dvd Fintype.card_pos (hd i)))).warm hl
    (fun i => (hx i).imp fun _ => dvd_trans (hd i))

lemma Warm.equiv (h : X.Warm) (e : ∀ i, X i ≃ Y i) : Y.Warm :=
  h.of_dvd fun i => dvd_of_eq (Fintype.card_congr (e i)).symm

lemma Warm.pair (h : X.Warm) (k : Y.Warm) : (X ◇ Y).Warm := by
  obtain ⟨_,hl,hx⟩ := h.smooth
  obtain ⟨_,hl',hy⟩ := k.smooth
  refine (h.hasRate.pair k.hasRate).warm (hl.mul hl') fun i => ?_
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  refine ⟨a+b, ?_⟩
  change Fintype.card (X i × Y i) ∣ _
  rw [Fintype.card_prod, mul_pow]
  exact mul_dvd_mul (ha.trans (pow_dvd_pow _ (Nat.le_add_right ..)))
    (hb.trans (pow_dvd_pow _ (Nat.le_add_left ..)))

end Safe

namespace FlagTests

namespace Table

variable {f : ValuationType} {X : Type} [Fintype X] {a : AddCommGroup X} (F : Table a)

open scoped Matrix.Norms.L2Operator in
lemma on_wing (h : f.Allows (Fintype.card X)) : f.On F.wing 1 := by
  classical
  cases f
  · rw [ValuationType.on_arch, ← sq_le_sq₀ (norm_nonneg F.wing) zero_le_one, one_pow,
      pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_mul]
    exact Matrix.l2_opNorm_one_le
  · exact ⟨zero_le_one, fun x k => (F.v_wing _ h x k).le⟩

lemma inMat_wing (hf : f.Armed) : InMat f.K F.wing := by
  intro x k
  rw [wing_apply]
  refine div_mem (hf _ ?_) (hf _ ?_)
  · apply IsAlgebraic.of_pow (Fintype.card_pos (α := X))
    rw [F.pow]
    exact isAlgebraic_one
  · apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [pow_two, rt_sq]
    exact isAlgebraic_natCast _

end Table

/-- Involutive shear. -/
def skew {X : Type} (a : AddCommGroup X) : X × X ≃ X × X where
  toFun p := (p.1,p.1-p.2)
  invFun p := (p.1,p.1-p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma skew_pair {X : Type} (a : AddCommGroup X) (x y : X) :
    skew a (x,y) = (x,x-y) := rfl

@[simp] lemma skew_symm {X : Type} (a : AddCommGroup X) : (skew a).symm = skew a := rfl

variable {m : ValuedScale ι}

/-- Shear gate. -/
abbrev shear (X : Safe m) (a : ∀ i, AddCommGroup (X i)) : X ◇ X ⇝ X ◇ X :=
  AdmissibleGate.perm fun i => skew (a i)

variable (X : Safe m) (hf : m.fire.Armed) (hX : X.Warm)
variable {a : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (a i))

/-- Fourier gate. -/
def wing (X : Safe m) (hf : m.fire.Armed) (hX : X.Warm)
    {a : ∀ i, AddCommGroup (X i)} (F : ∀ i, Table (a i)) : X ⇝ X where
  mat i := (F i).wing
  back i := (F i).dual.wing
  ok := .tight (by simp) (by simp)
    (.of_on (.of_forall fun i => Table.on_wing _ (hX.allows i)))
    (.of_on (.of_forall fun i => Table.on_wing _ (hX.allows i)))
  field i := Table.inMat_wing _ hf
  field' i := Table.inMat_wing _ hf

@[simp] lemma mat_wing (i : ι) : (wing X hf hX F).mat i = (F i).wing := rfl

lemma back_wing (i : ι) : (wing X hf hX F).back i = (F i).dual.wing := rfl

lemma wing_dual :
    wing X hf hX (fun i => (F i).dual) = invG (wing X hf hX F) :=
  AdmissibleGate.ext rfl

end FlagTests

end OAI.NumberTheory.Transcendence.PeriodBounds
