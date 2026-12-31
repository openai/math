module

public import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.FRep.Unitary
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# Operations on unitary parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {P Q : Param G}

@[simp] theorem unitary_zero : (0 : Param G).Unitary :=
  rep_zero.unitary.mpr FRep.unitary_zero

@[simp] theorem unitary_one : (1 : Param G).Unitary :=
  rep_one.unitary.mpr FRep.unitary_one

theorem Unitary.add (hp : P.Unitary) (hq : Q.Unitary) : (P + Q).Unitary :=
  (P.rep_add Q).unitary.mpr (hp.rep.prod hq.rep)

theorem Unitary.mul (hp : P.Unitary) (hq : Q.Unitary) : (P * Q).Unitary :=
  unitary_of_char (hp.rep.tensor hq.rep) (by simp)

theorem Unitary.rep_mul (hp : P.Unitary) (hq : Q.Unitary) :
    (P * Q).rep.Iso (P.rep.tensor Q.rep) :=
  rep_mul_of_semisimple _ _ (hp.rep.tensor hq.rep).semisimple

theorem Unitary.dual [ContinuousInv G] (hp : P.Unitary) : P.dual.Unitary :=
  P.rep_dual.unitary.mpr hp.rep.dual

@[simp] theorem unitary_dual [ContinuousInv G] : P.dual.Unitary ↔ P.Unitary :=
  ⟨fun h => by simpa using h.dual, Unitary.dual⟩

theorem Unitary.comp (hp : P.Unitary) (f : H →ₜ* G) : (P.comp f).Unitary :=
  unitary_of_char (hp.rep.comp f.toMonoidHom f.continuous)
    (funext fun x => (congr_fun P.char_rep (f x)).symm)

theorem Unitary.rep_comp (hp : P.Unitary) (f : H →ₜ* G) :
    (P.comp f).rep.Iso (P.rep.comp f.toMonoidHom) :=
  rep_iso _ (hp.rep.comp _ f.continuous).semisimple
    (funext fun x => (congr_fun P.char_rep (f x)).symm)

theorem Unitary.box {R : Param H} (hp : P.Unitary) (hr : R.Unitary) :
    (P.box R).Unitary :=
  (hp.comp _).mul (hr.comp _)

theorem unitary_line (χ : G →ₜ* ℂ) : (line χ).Unitary ↔ ∀ g, ‖χ g‖ = 1 := by
  refine ⟨fun h g => ?_, fun h => (rep_line χ).unitary.mpr
    (FRep.unitary_line _ χ.continuous h)⟩
  have hi : χ g⁻¹ = starRingEnd ℂ (χ g) := h.char_inv g
  have : ‖χ g‖ * ‖χ g‖ = 1 := by
    calc
      _ = ‖χ g‖ * ‖χ g⁻¹‖ := by simp only [hi, Complex.norm_conj]
      _ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
  exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp (by simpa)

theorem unitary_lineUnit (χ : G →ₜ* ℂˣ) :
    (lineUnit χ).Unitary ↔ ∀ g, ‖(χ g : ℂ)‖ = 1 :=
  unitary_line _

theorem Unitary.of_le (hq : Q.Unitary) (h : P ≤ Q) : P.Unitary := by
  obtain ⟨R, rfl⟩ := h
  have hu := (P.rep_add R).unitary.mp hq
  refine (FRep.UNITARY_iff _).mpr ⟨P.isContinuous_rep, fun x l => ?_⟩
  exact hu.bounded (x, 0) (l.comp (LinearMap.fst _ _ _))

@[simp] theorem unitary_add : (P + Q).Unitary ↔ P.Unitary ∧ Q.Unitary :=
  ⟨fun h => ⟨h.of_le le_self_add, h.of_le le_add_self⟩, fun h => h.1.add h.2⟩

@[simp] theorem unitary_multiset_sum (s : Multiset (Param G)) :
    s.sum.Unitary ↔ ∀ A ∈ s, A.Unitary := by
  induction s using Multiset.induction_on <;> simp [*]

@[simp] theorem unitary_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).Unitary ↔ ∀ i ∈ s, (p i).Unitary := by
  rw [Finset.sum, unitary_multiset_sum]
  simp

theorem unitary_iff_factors : P.Unitary ↔ ∀ A ∈ P.factors, A.Unitary := by
  rw [← unitary_multiset_sum, sum_factors]

theorem unitary_nsmul (n : ℕ) : (n • P).Unitary ↔ n = 0 ∨ P.Unitary := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, unitary_add, ih]; simp; exact Or.inr

theorem Unitary.nsmul (hp : P.Unitary) (n : ℕ) : (n • P).Unitary :=
  (unitary_nsmul n).mpr (.inr hp)

@[simp] theorem unitary_natCast (n : ℕ) : (n : Param G).Unitary := by
  simpa using (unitary_one (G := G)).nsmul n

theorem Unitary.pow (hp : P.Unitary) (n : ℕ) : (P ^ n).Unitary := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- Subsemiring of unitary parameters. -/
def unitarySubsemiring : Subsemiring (Param G) where
  carrier := {P | P.Unitary}
  zero_mem' := unitary_zero
  add_mem' := Unitary.add
  one_mem' := unitary_one
  mul_mem' := Unitary.mul

@[simp] theorem mem_unitarySubsemiring : P ∈ unitarySubsemiring ↔ P.Unitary := Iff.rfl

end OAI.NumberTheory.Langlands.Param
