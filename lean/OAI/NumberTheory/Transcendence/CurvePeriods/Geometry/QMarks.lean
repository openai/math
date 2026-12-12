module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks
public import Mathlib.NumberTheory.Padics.PadicNumbers
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Marking places of ℚ by ordinary primes

Statement `IntegerEquivalence`: integer formulation of the joint subspace property.
Includes convenience API for defining things on `qMarks s`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

theorem qMarksPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] qMarksPrimeFact

private theorem qFinPlace_exists (p : Nat.Primes) :
    ∃ v : FinPlace ℚ, v.resPrime = p := by
  obtain ⟨v⟩ : Nonempty (PPlace ℚ p.val) := inferInstance
  exact ⟨v.1, Subtype.ext v.property⟩

theorem resPrime_bijective : Function.Bijective (FinPlace.resPrime (K := ℚ)) :=
  ⟨FinPlace.rat_resPrime_injective, qFinPlace_exists⟩

def qFinPlace : Nat.Primes ≃ FinPlace ℚ :=
  (Equiv.ofBijective _ resPrime_bijective).symm

@[simp] lemma qFinPlace_resPrime (p : Nat.Primes) :
    (qFinPlace p).resPrime = p := qFinPlace.symm_apply_apply p

def qMarks (s : Finset Nat.Primes) : Marks ℚ := ⟨s.map qFinPlace.toEmbedding⟩

theorem qMarks_surjective : Function.Surjective qMarks := by
  rintro ⟨s⟩
  obtain ⟨t,rfl⟩ := qFinPlace.finsetCongr.surjective s
  exact ⟨t,rfl⟩

namespace qMarks
variable (s : Finset Nat.Primes)

def finIndex : s ≃ (qMarks s).finite :=
  qFinPlace.subtypeEquiv (by simp [qMarks])

abbrev arch : qMarks s := (qMarks s).inf default
abbrev fin {s : Finset Nat.Primes} (p : s) : qMarks s := (qMarks s).fin (finIndex s p)

lemma fin_val (p : s) : (fin p).val = Place.fin (qFinPlace p.val) := rfl

def equiv : Option s ≃ qMarks s :=
  (Equiv.optionEquivSumPUnit.{0} _).trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.equivPUnit _).symm (finIndex s)).trans (qMarks s).equiv))

lemma equiv_none : equiv s none = arch s := rfl
lemma equiv_some (p : s) : equiv s (some p) = fin p := rfl

variable {s}

@[to_additive]
lemma prod {M : Type*} [CommMonoid M] (f : qMarks s → M) :
    ∏ v, f v = f (arch s) * ∏ p, f (fin p) := by
  rw [← (equiv s).prod_comp f, Fintype.prod_option]
  rfl

@[elab_as_elim] def elim {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) (v : qMarks s) : motive v :=
  Equiv.piCongrLeft motive (equiv s) (Option.rec a b) v

@[simp] lemma elim_arch {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) :
    elim (motive := motive) a b (arch s) = a :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive := fun j => motive (equiv s j)) a b) none

@[simp] lemma elim_fin {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) (p) :
    elim (motive := motive) a b (fin p) = b p :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive := fun j => motive (equiv s j)) a b) (some p)

-- Match the instance in JointSubspace specialized to ℚ. It agrees with
-- DivisionRing.toRatAlgebra, but not necessarily at instances transparency.
attribute [local instance 2000] Place.instAlgebraCompletion

lemma completion_exists_equiv (v : Place ℚ) (R : Type*) [NormedField R] [CharZero R]
    [CompleteSpace R] (hd : DenseRange fun q : ℚ => (q : R))
    (h : ∀ q : ℚ, ‖(q : R)‖ = v.abv q) :
    ∃ e : v.Completion ≃ₐ[ℚ] R, ∀ x, ‖e x‖ = ‖x‖ := by
  let f := v.extend (Rat.castHom R) h
  have hrange := (v.extend_isometry (Rat.castHom R) h).isClosedEmbedding.isClosed_range
  have surj : Function.Surjective f := fun y =>
    hrange.closure_subset (closure_mono (by
      rintro _ ⟨q,rfl⟩
      exact ⟨_, v.extend_apply _ h q⟩) (hd y))
  exact ⟨AlgEquiv.ofBijective f.toRatAlgHom ⟨f.injective, surj⟩, v.norm_extend _ h⟩

lemma arch_exists_equiv (s : Finset Nat.Primes) :
    ∃ e : (arch s).val.Completion ≃ₐ[ℚ] ℝ, ∀ x, ‖e x‖ = ‖x‖ := by
  apply completion_exists_equiv _ _ Rat.denseRange_cast
  intro q
  change _ = (default : NumberField.InfinitePlace ℚ) q
  simpa using (default : NumberField.InfinitePlace ℚ).map_ratCast q |>.symm

def archEquiv (s : Finset Nat.Primes) : (arch s).val.Completion ≃ₐ[ℚ] ℝ :=
  (arch_exists_equiv s).choose

@[simp] lemma norm_archEquiv (x) : ‖archEquiv s x‖ = ‖x‖ :=
  (arch_exists_equiv s).choose_spec x

lemma fin_exists_equiv (p : s) :
    ∃ e : (fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val], ∀ x, ‖e x‖ = ‖x‖ := by
  apply completion_exists_equiv _ _ (Padic.denseRange_ratCast _)
  intro q
  let w : PPlace ℚ p.val.val := ⟨qFinPlace p, congrArg Subtype.val (qFinPlace_resPrime _)⟩
  change _ = w.val.abv q
  simpa using (w.abv_ratCast q).symm

def finEquiv (p : s) : (fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val] :=
  (fin_exists_equiv p).choose

@[simp] lemma norm_finEquiv (p : s) (x) : ‖finEquiv p x‖ = ‖x‖ :=
  (fin_exists_equiv p).choose_spec x

variable (E : IntermediateField ℚ ℝ) (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val])

def coeff : LocalCoeff (qMarks s) :=
  elim (E.comap (archEquiv s).toAlgHom) (fun p => (D p).comap (finEquiv p).toAlgHom)

lemma coeff_arch : coeff E D (arch s) = E.comap (archEquiv s).toAlgHom := by
  rw [coeff, elim_arch]

lemma coeff_fin (p : s) : coeff E D (fin p) = (D p).comap (finEquiv p).toAlgHom := by
  rw [coeff, elim_fin]

lemma coeff_surjective (C : LocalCoeff (qMarks s)) : ∃ E D, coeff E D = C := by
  exact ⟨(C _).map (archEquiv s).toAlgHom, fun p => (C _).map (finEquiv p).toAlgHom,
    funext (elim (by rw [coeff_arch, IntermediateField.comap_map])
      (fun _ => by rw [coeff_fin, IntermediateField.comap_map]))⟩

end qMarks

/-- Equivalence of the integer and joint formulations. -/
def IntegerEquivalence : Prop :=
  ∀ (s : Finset Nat.Primes) (E : IntermediateField ℚ ℝ)
    (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val]),
    IntegerProduct s E D ↔ JointSubspace (qMarks s) (qMarks.coeff E D)

end OAI.NumberTheory.Transcendence.CurvePeriods
