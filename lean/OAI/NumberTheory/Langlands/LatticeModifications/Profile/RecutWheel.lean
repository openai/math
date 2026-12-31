module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
import Mathlib.Algebra.BigOperators.Fin

/-!
# Recuts on profiles

Rotate any number of legs any number of times. Data: the correspondence
of legs and a shift for each, with a simple cocycle condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

variable {n : ℕ} {E : Type}

variable {m : ℕ} (i : Fin m)

def wrap : ℤ := if i.val = 0 then 1 else 0

def rest : Fin m := ⟨if i.val = 0 then m-1 else i.val-1, by split <;> omega⟩

lemma rest_start (hi : i.val = 0) : (rest i).succ = Fin.last m := by
  ext
  simp [rest,hi]
  omega

lemma rest_other (hi : i.val ≠ 0) : (rest i).succ = i.castSucc := by
  ext
  simp [rest,hi]
  omega

/-- Rotor on a profile. -/
structure Wheel (P : Profile n E) (θ : Equiv.Perm E) where
  word : List (Step n E)
  e : P.Leg ≃ Fin word.length
  k : P.Leg → ℤ
  step : ∀ i, word.get (e i) = (P.word.get i).map (θ ^ k i)
  e_rest : ∀ i, e (rest i) = rest (e i)
  cocycle : ∀ i, k i + wrap i = wrap (e i) + k (rest i)

namespace Wheel

variable {P : Profile n E} {θ : Equiv.Perm E} (r : P.Wheel θ)

abbrev dst : Profile n E := { P with word := r.word }

lemma step_eq (i : P.Leg) :
    r.dst.step (.inl (r.e i)) = (P.step (.inl i)).map (θ ^ r.k i) := r.step i

abbrev panel : P.Panel ≃ r.dst.Panel :=
  Equiv.sumCongr r.e (Equiv.refl _)

def refl (P : Profile n E) (θ : Equiv.Perm E) : P.Wheel θ where
  word := P.word
  e := Equiv.refl _
  k _ := 0
  step _ := by rw [zpow_zero]; rfl
  e_rest _ := rfl
  cocycle _ := by simp

lemma back_rest i : r.e.symm (rest i) = rest (r.e.symm i) := by
  apply r.e.injective
  simp [r.e_rest]

abbrev symm : r.dst.Wheel θ where
  word := P.word
  e := r.e.symm
  k i := -r.k (r.e.symm i)
  step i := by
    obtain ⟨j,rfl⟩ := r.e.surjective i
    change _ = (r.word.get _).map _
    rw [r.step,r.e.symm_apply_apply,zpow_neg]
    exact Step.ext ((θ ^ r.k j).symm_apply_apply _).symm rfl rfl
  e_rest := r.back_rest
  cocycle i := by
    rw [r.back_rest]
    have h := r.cocycle (r.e.symm i)
    rw [r.e.apply_symm_apply] at h
    omega

lemma len : P.word.length = r.word.length := Fin.equiv_iff_eq.mp ⟨r.e⟩

lemma err {a : E → ℤ} (ha : ∀ i, a (θ i) = a i) (i : E) (k : ℤ) : a ((θ ^ k) i) = a i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,ha,ih]
  | pred k ih =>
    have e := zpow_add θ 1 (- (k:ℤ) - 1)
    rw [zpow_one,show 1+(-(k:ℤ)-1) = -k by omega] at e
    rw [← ha,← Equiv.Perm.mul_apply,← e,ih]

lemma charge (a : E → ℤ) (ha : ∀ i, a (θ i) = a i) :
    Step.chargeSum r.word a = Step.chargeSum P.word a := by
  simp only [Step.chargeSum]
  conv_lhs => rw [← List.ofFn_get r.word]
  conv_rhs => rw [← List.ofFn_get P.word]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  symm
  apply Fintype.sum_equiv r.e
  intro i
  rw [r.step,Step.map_factor,err ha,Step.map_charge]

lemma neutral (h : Neutral θ P.word) : Neutral θ r.dst.word :=
  fun a ha => (r.charge a ha).trans (h a ha)

end Wheel
end OAI.NumberTheory.Langlands.LatticeModifications.Profile
