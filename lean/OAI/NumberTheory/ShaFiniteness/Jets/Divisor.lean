module

public import OAI.NumberTheory.RankCircuits.EC.Weight
public import OAI.NumberTheory.ShaFiniteness.Jets.Vanishing

/-!
# Divisors on the uniformized curve

Points are all geometric; a divisor is a finite integer combination.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Filter

abbrev Divisor := Pt →₀ ℤ

namespace Divisor

variable {D D' : Divisor} {P Q : Pt}

def atom (P : Pt) : Divisor := Finsupp.single P 1

lemma atom_apply [DecidableEq Pt] (P Q) :
    atom P Q = if Q = P then 1 else 0 := by simp [atom, Finsupp.single_apply, eq_comm]

@[simp] lemma atom_self (P) : atom P P = 1 := Finsupp.single_eq_same

@[simp] lemma atom_ne (h : Q ≠ P) : atom P Q = 0 := by
  classical
  simp [atom_apply, h]

lemma atom_nonneg (P) : 0 ≤ atom P := by
  classical
  intro Q; simp [atom_apply]; split <;> decide

lemma atom_le (h : 0 ≤ D) (hp : 0 < D P) : atom P ≤ D := by
  intro Q
  by_cases he : Q = P
  · rw [he, atom_self]; omega
  · rw [atom_ne he]; exact h Q

@[simp] lemma pos_apply (D : Divisor) (P) : D⁺ P = max (D P) 0 := rfl

@[simp] lemma neg_apply (D : Divisor) (P) : D⁻ P = max (-D P) 0 := rfl

lemma generic_zero (D : Divisor) : ∀ᶠ P in cofinite, D P = 0 := by
  rw [Filter.eventually_cofinite]
  exact (D.support.finite_toSet).subset (fun P h => Finsupp.mem_support_iff.mpr h)

/-- Extend a function additively to divisors. -/
def extend {G : Type*} [AddCommGroup G] (φ : Pt → G) : Divisor →+ G :=
  Finsupp.liftAddHom fun P => zmultiplesHom G (φ P)

lemma extend_apply {G : Type*} [AddCommGroup G] (φ : Pt → G) (D) :
    extend φ D = D.sum (fun P n => n • φ P) := rfl

@[simp] lemma extend_atom {G : Type*} [AddCommGroup G] (φ : Pt → G) (P) :
    extend φ (atom P) = φ P := by
  rw [extend, atom, Finsupp.liftAddHom_apply_single]
  exact one_smul ℤ _

def degree : Divisor →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id _

lemma degree_apply (D) : degree D = D.sum (fun _ n => n) := rfl

@[simp] lemma degree_atom (P) : degree (atom P) = 1 := by
  rw [degree, atom, Finsupp.liftAddHom_apply_single]; rfl

def abelSum : Divisor →+ Pt := extend id

@[simp] lemma abelSum_atom (P) : abelSum (atom P) = P := extend_atom id P

lemma degree_nonneg (h : 0 ≤ D) : 0 ≤ degree D := by
  rw [degree_apply]; exact Finsupp.sum_nonneg (fun P _ => h P)

lemma has_pos (h : 0 ≤ D) (hne : D ≠ 0) : ∃ P, 0 < D P := by
  by_contra! h'
  exact hne (le_antisymm (show D ≤ 0 from h') h)

lemma degree_mono : Monotone degree := by
  intro D D' h
  simpa using degree_nonneg (sub_nonneg.mpr h)

lemma zero_of_degree (h : 0 ≤ D) (hd : degree D ≤ 0) : D = 0 := by
  by_contra ne
  obtain ⟨P,hP⟩ := has_pos h ne
  have := degree_mono (atom_le h hP)
  rw [degree_atom] at this
  omega

lemma eq_of_degree (h : D ≤ D') (hd : degree D' ≤ degree D) : D = D' :=
  (sub_eq_zero.mp (zero_of_degree (sub_nonneg.mpr h) (by simpa))).symm

lemma induction_nonneg {motive : Divisor → Prop} (zero : motive 0)
    (step : ∀ D, 0 ≤ D → motive D → ∀ P, motive (D + atom P))
    (D : Divisor) (h : 0 ≤ D) : motive D := by
  induction n : (degree D).toNat generalizing D with
  | zero => rwa [zero_of_degree h (by omega)]
  | succ n ih =>
    have hne : D ≠ 0 := by rintro rfl; simp at n
    obtain ⟨P,hP⟩ := has_pos h hne
    have h' := sub_nonneg.mpr (atom_le h hP)
    simpa using step _ h' (ih _ h' (by rw [map_sub, degree_atom]; omega)) P

variable (E : Geo) (w : World)

/-- The Green product, always positive by setting individual distances
to 1 at zero. Away from the support this convention has no effect. -/
def green (D : Divisor) (P : Pt) : ℝ :=
  Real.exp (extend (fun Q => Real.log (E.delta w (P - Q))) D)

lemma green_pos (D P) : 0 < green E w D P := Real.exp_pos _

@[simp] lemma green_zero (P) : green E w 0 P = 1 := by simp [green]

lemma green_add (D D' P) :
    green E w (D + D') P = green E w D P * green E w D' P := by
  simp [green, Real.exp_add]

lemma green_sub (D D' P) :
    green E w (D - D') P = green E w D P / green E w D' P := by
  simp [green, Real.exp_sub]

lemma green_nsmul (n : ℕ) (D P) :
    green E w (n • D) P = green E w D P ^ n := by
  simp [green, Real.exp_nat_mul]

lemma green_atom (hne : P ≠ Q) :
    green E w (atom Q) P = E.delta w (P - Q) := by
  rw [green, extend_atom, Real.exp_log (E.delta_pos w (sub_ne_zero.mpr hne))]

end Divisor
end OAI.NumberTheory.ShaFiniteness.Jets
