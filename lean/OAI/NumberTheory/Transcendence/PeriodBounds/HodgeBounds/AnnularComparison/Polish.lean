module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectGate
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ElementaryActions


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Matrix Equiv Filter Real
open scoped Matrix.Norms.L2Operator
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- Exponentially accurate approximation of the permutation action. -/
def Accurate (F : ThermalInput) (X : Safe F.C.mood)
    (u : ∀ i, Matrix (X i) (X i) ℂ) (p : ∀ i, Perm (X i)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in F.b.U, ‖u i - (p i).pmat ℂ‖ ≤ exp (-c / F.b.t i)

namespace PairedAnnuli

variable (b : PairedAnnuli)

/-- Radius-dependent growth profile on the annulus. -/
def growth (A : ℝ) (z : ℂ) : ℝ :=
  A * (1 - log (‖z‖ ^ (b.e : ℕ)))

/-- Growth budget at the inner boundary. -/
def allowance (A : ℝ) : ℝ := A * (1 + b.S)

/-- Twice growth budget at the outer boundary. -/
def slip (A : ℝ) : ℝ := 2 * (A * (1 - log b.c'))

/-- Cost of removing the truncation in the annular comparison. -/
def loss (A : ℝ) : ℝ := (1 - b.h) * b.slip A / b.h

lemma slip_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ b.slip A :=
  mul_nonneg (by norm_num) (mul_nonneg hA
    (by linarith [log_nonpos b.c'_pos.le b.right_le]))

lemma growth_half {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : z ∈ b.shell) :
    b.slip A / 2 ≤ b.growth A z := by
  rw [growth, slip, mul_div_cancel_left₀ _ (by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (log_le_log (b.norm_pow_pos hz) hz.2) _) hA

lemma growth_nonneg {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : z ∈ b.shell) :
    0 ≤ b.growth A z :=
  (div_nonneg (b.slip_nonneg hA) (by norm_num : (0:ℝ) ≤ 2)).trans (b.growth_half hA hz)

lemma growth_le {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : z ∈ b.shell) :
    b.growth A z ≤ b.allowance A := by
  refine mul_le_mul_of_nonneg_left ?_ hA
  have := log_le_log (exp_pos _) hz.1
  rw [log_exp] at this
  linarith

lemma growth_outer (A : ℝ) {z : ℂ} (hz : ‖z‖ = b.high) :
    b.growth A z = b.slip A / 2 := by
  rw [growth, hz, high_pow, slip, mul_div_cancel_left₀ _ (by norm_num)]

lemma growth_phase (A : ℝ) (θ : Circle) :
    b.growth A (b.phase θ) = b.allowance A := by
  rw [growth, norm_phase, low_pow, log_exp, sub_neg_eq_add, allowance]

lemma loss_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ b.loss A :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr b.h_lt.le) (b.slip_nonneg hA)) b.h_pos.le

/-- Exact expression for the loss. -/
lemma loss_eq (A : ℝ) :
    b.loss A = (b.S + log b.c) * b.slip A / (log b.c' - log b.c) := by
  rw [loss, h]
  have := b.log_margin_pos
  field_simp
  ring

lemma loss_le {A : ℝ} (hA : 0 ≤ A) :
    b.loss A ≤ b.S * b.slip A / (log b.c' - log b.c) := by
  rw [loss_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_of_nonpos_right (log_nonpos b.c_pos.le (b.lt_right.le.trans b.right_le)))
    (b.slip_nonneg hA)) (sub_nonneg.mpr (log_lt_log b.c_pos b.lt_right).le)

/-- An annular gate family. Determinant of modulus one. Growth
assumption eventual along the cloud ultrafilter, uniform on the shell. -/
structure Polished (F : ThermalInput) (X : Safe F.C.mood)
    (u : ∀ i, ℂ → GL (X i) ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  det (i : F.ι) (z : ℂ) (hz : z ∈ b.shell) : ‖(u i z).val.det‖ = 1
  cont (i : F.ι) (p q : X i) : ContinuousOn (fun z => (u i z).val p q) b.shell
  hol (i : F.ι) (p q : X i) : DifferentiableOn ℂ (fun z => (u i z).val p q) b.domain
  bound : ∀ᶠ i in F.b.U, ∀ z ∈ b.shell,
    ‖(u i z).val‖ ≤ exp (b.growth A z / F.b.t i) ∧
    ‖(u i z)⁻¹.val‖ ≤ exp (b.growth A z / F.b.t i)

namespace Polished

variable {b} {F : ThermalInput} {X : Safe F.C.mood}
  {u : ∀ i, ℂ → GL (X i) ℂ} {A : ℝ} (P : b.Polished F X u A)

include P

lemma norm (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) :
    ∀ᶠ i in F.b.U,
      ‖(u i (z i)).val‖ ≤ exp (b.allowance A / F.b.t i) ∧
      ‖(u i (z i))⁻¹.val‖ ≤ exp (b.allowance A / F.b.t i) := by
  filter_upwards [P.bound] with i hi
  have le := exp_le_exp.mpr (div_le_div_of_nonneg_right
    (b.growth_le P.nonneg (hz i)) (F.b.t_pos i).le)
  exact ⟨(hi _ (hz i)).1.trans le, (hi _ (hz i)).2.trans le⟩

def mov (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) : Mov X X where
  mat i := (u i (z i)).val
  back i := (u i (z i))⁻¹.val
  forward _ := Units.val_inv _
  backward _ := Units.inv_val _
  field := .top
  field' := .top
  bounded := ⟨b.allowance A, (P.norm z hz).mono fun _ h => ValuationType.on_arch.mpr h.1⟩
  bounded' := ⟨b.allowance A, (P.norm z hz).mono fun _ h => ValuationType.on_arch.mpr h.2⟩

lemma flat (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) :
    (P.mov z hz).Flat :=
  Mov.flat_of_det _ (.of_forall fun i => P.det i _ (hz i))

variable [DisplacementTheory]

/-- Evaluation at any clouds of arguments on the shell. -/
def eval (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) : X ⇝ X :=
  (P.mov z hz).toAdmissibleGate (P.flat z hz)

lemma eval_mat (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) (i : F.ι) :
    (P.eval z hz).mat i = (u i (z i)).val := rfl

def root : X ⇝ X :=
  P.eval (fun _ => b.root) (fun _ => b.domain_subset_shell b.root_mem)

lemma root_mat (i : F.ι) : P.root.mat i = (u i b.root).val := rfl

def phase (θ : F.ι → Circle) : X ⇝ X :=
  P.eval (fun i => b.phase (θ i)) (fun _ => b.phase_mem _)

lemma phase_mat (θ : F.ι → Circle) (i : F.ι) :
    (P.phase θ).mat i = (u i (b.phase (θ i))).val := rfl

end Polished

/-- Inertia hypothesis at annulus lifts, by a main register
permutation commuting with `g`. Use `g = 1` if no translation. -/
def Deck (F : ThermalInput) (M E S : Safe F.C.mood)
    (u : ∀ i, ℂ → GL (Rect.ax M E S i) ℂ) (g : ∀ i, Perm (M i)) : Prop :=
  ∀ i z, z ∈ b.shell → ∀ w, w ∈ b.shell → z ^ (b.e : ℕ) = w ^ (b.e : ℕ) →
    ∃ d : Perm (M i), Commute d (g i) ∧ pm ℂ (Rect.turn d) * u i z = u i w * pm ℂ (Rect.turn d)

lemma Deck.one {b : PairedAnnuli} {F : ThermalInput} {M E S : Safe F.C.mood}
    {u : ∀ i, ℂ → GL (Rect.ax M E S i) ℂ} {g : ∀ i, Perm (M i)}
    (h : b.Deck F M E S u g) : b.Deck F M E S u 1 := by
  intro i z hz w hw eq
  obtain ⟨d, -, hd⟩ := h i z hz w hw eq
  exact ⟨d, Commute.one_right _, hd⟩

end PairedAnnuli
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
