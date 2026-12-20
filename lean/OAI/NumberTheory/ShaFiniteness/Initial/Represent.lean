module
public import OAI.NumberTheory.ShaFiniteness.Op.Basic
public import OAI.NumberTheory.RankCircuits.Square.RowHt
public import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Operator representation, standard
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

namespace Represent

open Classical

variable {S I G K : Type} [Field K]

def act (m : G → Equiv.Perm I) (a : MonoidAlgebra K G) : Matrix I I K :=
  Matrix.of fun i j => a.coeff.sum (fun g x => if i = m g j then x else 0)

variable (m : G → Equiv.Perm I)

@[simp] theorem act_zero : act m (0 : MonoidAlgebra K G) = 0 := by
  ext; simp [act]

@[simp] theorem act_add (a b : MonoidAlgebra K G) : act m (a+b) = act m a + act m b := by
  ext; simp [act]
  apply Finsupp.sum_add_index'
  · simp
  · intros; split <;> simp

@[simp] theorem act_single (g : G) (x : K) (i j) :
    act m (MonoidAlgebra.single g x) i j = if i = m g j then x else 0 := by
  simp [act]

theorem act_sum {ι : Type} {s : Finset ι} (f : ι → MonoidAlgebra K G) :
    act m (∑ i ∈ s, f i) = ∑ i ∈ s, act m (f i) :=
  map_sum (⟨⟨act m, act_zero m⟩, act_add m⟩ : _ →+ Matrix I I K) ..

set_option backward.isDefEq.respectTransparency false in
theorem act_mul [Fintype I] [Group G] (a b : MonoidAlgebra K G)
    (hm : ∀ g ∈ a.coeff.support, ∀ h ∈ b.coeff.support, m (g*h) = m g * m h) :
    act m (a*b) = act m a * act m b := by
  rw [←a.sum_coeff_single, ←b.sum_coeff_single]
  simp only [Finsupp.sum, Finset.sum_mul, act_sum]
  simp only [Finset.mul_sum, act_sum]
  refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => ?_
  ext i j
  rw [MonoidAlgebra.single_mul_single, act_single, hm g hg h hh]
  simp [Matrix.mul_apply, mul_ite, ite_mul]

def send (A : Matrix S S (MonoidAlgebra K G)) : Matrix (I × S) (I × S) K :=
  Matrix.of fun i j => act m (A i.2 j.2) i.1 j.1

@[simp] theorem send_apply (A : Matrix S S (MonoidAlgebra K G)) (i j) :
    send m A i j = act m (A i.2 j.2) i.1 j.1 := rfl

theorem send_zero : send m (0 : Matrix S S (MonoidAlgebra K G)) = 0 := by ext; simp

theorem send_add (A B : Matrix S S (MonoidAlgebra K G)) :
    send m (A+B) = send m A + send m B := by ext; simp

theorem send_mul [Group G] [Fintype I] [Fintype S] (A B : Matrix S S (MonoidAlgebra K G))
    (hm : ∀ i j k, ∀ g ∈ (A i k).coeff.support, ∀ h ∈ (B k j).coeff.support,
      m (g*h) = m g * m h) :
    send m (A*B) = send m A * send m B := by
  ext i j
  rw [send_apply, Matrix.mul_apply, act_sum, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_mul _ _ _ (hm _ _ _), Matrix.mul_apply]
  rfl

theorem send_ok (A : Matrix S S (MonoidAlgebra K G))
    (h : ∀ i j g, IsIntegral ℤ ((A i j).coeff g)) :
    Integral (send m A) := by
  intro i j
  rw [send_apply, act, Matrix.of_apply, Finsupp.sum]
  exact IsIntegral.sum _ (fun _ _ => by split; exact h ..; exact isIntegral_zero)

theorem send_local (A : Matrix S S (MonoidAlgebra K G)) {p : Nat.Primes} (v : FinEmb K p)
    (h : ∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1) (i j) :
    ‖v (send m A i j)‖ ≤ 1 := by
  change send m A i j ∈ (cpInt p).toSubring.comap v
  rw [send_apply, act, Matrix.of_apply, Finsupp.sum]
  exact sum_mem (fun _ _ => by split; exact h ..; exact zero_mem _)

theorem act_ht [Fintype I] (a : MonoidAlgebra K G) (v : Arch K) (i : I) :
    ∑ j, ‖v (act m a i j)‖ ≤ ∑ g ∈ a.coeff.support, ‖v (a.coeff g)‖ := by
  simp only [act, Matrix.of_apply, Finsupp.sum, map_sum]
  refine (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  simp [←Equiv.symm_apply_eq, apply_ite]

open Real
theorem send_ht [NumberField K] [Finite I] [Finite S] [Nonempty S]
    (A : Matrix S S (MonoidAlgebra K G))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ exp c)
    (s : Set G) (hs : s.Finite)
    (hsupp : ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ s) :
    rowHt (send m A) ≤ log (Nat.card S) + (log ((s.ncard:ℝ)+1) + c) := by
  let := Fintype.ofFinite I

  let := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  refine rowHt_le.mpr ⟨add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (add_nonneg (log_nonneg (by simp)) hc), fun v i => ?_⟩
  rw [Fintype.sum_prod_type_right, exp_add, exp_add, exp_log (by positivity), exp_log (by positivity)]
  have mid (j : S) : ∑ k, ‖v (send m A i (k,j))‖ ≤ ((s.ncard:ℝ)+1) * exp c := by
    have sz : (A i.2 j).coeff.support.card ≤ s.ncard := by
      rw [←Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun _ h => hsupp _ _ _ (Finsupp.mem_support_iff.mp h)) hs
    refine (act_ht _ _ _ _).trans ((Finset.sum_le_sum fun g _ => h _ _ g v).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr sz).trans (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => mid j)

end Represent
end OAI.NumberTheory.ShaFiniteness.Init
