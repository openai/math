module

public import OAI.NumberTheory.ShaFiniteness.Adelic.CRT
import OAI.NumberTheory.ShaFiniteness.Adelic.Discriminant
import OAI.NumberTheory.ShaFiniteness.Green.Galois

/-!
# Approximation of sections

Sections are represented by functions on a type `X` (geometric points),
equipped with a covariance condition.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module

namespace OAI.NumberTheory.ShaFiniteness

/-- Extract a basis of the subspace from a spanning family. -/
theorem subspace_basis_subset {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (D : Submodule F V) [FiniteDimensional F D]
    {s : Set V} (h : Submodule.span F s = D) :
    ∃ b : Basis (Fin (finrank F D)) F D, ∀ i, (b i : V) ∈ s := by
  apply exists_basis_subset (Module.finBasis F D) (s := D.subtype ⁻¹' s)
  apply Submodule.map_injective_of_injective D.subtype_injective
  rw [Submodule.map_span, Set.image_preimage_eq_of_subset ?_, h, Submodule.map_subtype_top]
  intro x hx
  exact ⟨⟨x,h ▸ Submodule.subset_span hx⟩,rfl⟩

variable {X : Type*}

/-- Covariance of sections. -/
def Covariant (act : AutC → X → X) (K : Amb) (f : X → ℂ) : Prop :=
  ∀ g, Fixes g K → ∀ x, f (act g x) = g (f x)

variable {act : AutC → X → X} {K : Amb} {ι : Type*} [Fintype ι]

variable {D : Submodule ℂ (X → ℂ)}

theorem basis_eval (b : Basis ι ℂ D) (c : ι → ℂ) (x : X) :
    (b.equivFun.symm c).val x = ∑ i, c i * (b i).val x := by
  simp [Basis.equivFun_symm_apply, Finset.sum_apply]

theorem covariant_iff (b : Basis ι ℂ D) (hb : ∀ i, Covariant act K (b i))
    (c : ι → ℂ) :
    Covariant act K (b.equivFun.symm c) ↔ ∀ i, c i ∈ K := by
  constructor
  · intro h i
    refine mem_iff_fixed.mpr fun g hg => ?_
    have hvec : (fun i => g.symm (c i)) = c := by
      apply b.equivFun.symm.injective
      ext x
      apply g.injective
      rw [← h g hg, basis_eval, basis_eval]
      simp only [map_sum, map_mul, RingEquiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hb j g hg]
    exact (congrArg g (congrFun hvec.symm i)).trans (g.apply_symm_apply _)
  · intro h g hg x
    rw [basis_eval, basis_eval, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb i g hg, map_mul, hg _ (h i)]

theorem basis_bound_fin {p : Nat.Primes} (e : Pad p)
    (b : Basis ι ℂ D) (c : ι → ℂ) (x : X)
    {w B C : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ i, ‖e ((b i).val x)‖ * w ≤ B)
    (hc : ∀ i, ‖e (c i)‖ ≤ C) :
    ‖e ((b.equivFun.symm c).val x)‖ * w ≤ C * B := by
  rcases hw.eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact mul_nonneg hC hB
  rw [basis_eval, map_sum, ← le_div_iff₀ h]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  rw [map_mul, norm_mul, le_div_iff₀ h, mul_assoc]
  exact mul_le_mul (hc i) (hb i) (by positivity) hC

theorem basis_bound_arch (e : AutC)
    (b : Basis ι ℂ D) (c : ι → ℂ) (x : X)
    {w B C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hb : ∀ i, ‖e ((b i).val x)‖ * w ≤ B)
    (hc : ∀ i, ‖e (c i)‖ ≤ C) :
    ‖e ((b.equivFun.symm c).val x)‖ * w ≤ Fintype.card ι * (C * B) := by
  rw [basis_eval, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hw).trans ?_
  rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul, norm_mul, mul_assoc]
  exact mul_le_mul (hc i) (hb i) (by positivity) hC

variable (D act)

/-- Section approximation. Pointwise bounds are available with arbitrary
nonnegative weights `w` and benchmarks `B` (e.g. depending on the world and
on the point). -/
theorem section_target [FiniteDimensional ℂ D] (K : Amb) [NumberField K]
    (s : Set (X → ℂ)) (hs : Submodule.span ℂ s = D)
    (hsK : ∀ f ∈ s, Covariant act K f)
    (S : Finset Nat.Primes) (n : Nat.Primes → ℕ)
    (t : ∀ p, Pad p → X → ℂ)
    (ht : ∀ p ∈ S, ∀ e, IsRep K e → t p e ∈ D ∧ Covariant act (K ⊔ padQ e) (t p e)) :
    ∃ f ∈ D, Covariant act K f ∧
      (∀ p ∈ S, ∀ e : Pad p, IsRep K e → ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
        (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) →
        ‖e (f x - t p e x)‖ * w ≤ (p.val : ℝ)⁻¹ ^ n p * B) ∧
      (∀ p ∉ S, ∀ e : Pad p, ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
        (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) → ‖e (f x)‖ * w ≤ B) ∧
      (∀ e : AutC, ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
        (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) →
        ‖e (f x)‖ * w ≤
          exp (log (finrank ℂ D) + (adelicCost K + ∑ p ∈ S, n p * log p.val)) * B) := by
  classical
  obtain ⟨b,hb⟩ := subspace_basis_subset D hs
  have hbK := fun i => hsK _ (hb i)
  have hac (p : Nat.Primes) (e : Pad p) :
      ∃ a, p ∈ S → IsRep K e →
        (b.equivFun.symm a).val = t p e ∧ ∀ i, a i ∈ K ⊔ padQ e := by
    by_cases h : p ∈ S ∧ IsRep K e
    · obtain ⟨htD,htK⟩ := ht p h.1 e h.2
      obtain ⟨a,ha⟩ := b.equivFun.symm.surjective ⟨_,htD⟩
      have hae : (b.equivFun.symm a).val = t p e := congrArg Subtype.val ha
      refine ⟨a, fun _ _ => ⟨hae, (covariant_iff b ?_ a).mp (hae.symm ▸ htK)⟩⟩
      exact fun i g hg => hbK i g (hg.mono le_sup_left)
    · exact ⟨0, fun hp he => (h ⟨hp,he⟩).elim⟩
  choose a ha using hac
  choose cK hc hc' hc'' using fun i => adelic_target K S n (fun p e => a p e i)
    (fun p hp e he => (ha p e hp he).2 i)
  let c := fun i => (cK i : ℂ)
  refine ⟨(b.equivFun.symm c).val, (b.equivFun.symm c).property,
    (covariant_iff b hbK c).mpr (fun i => (cK i).property), ?_, ?_, ?_⟩
  · intro p hp e he x w B hw hB h
    have hd : (b.equivFun.symm (c - a p e)).val x =
        (b.equivFun.symm c).val x - t p e x := by
      rw [map_sub, ← (ha p e hp he).1]
      rfl
    rw [← hd]
    exact basis_bound_fin e b _ x hw hB (by positivity) (fun i => h _ (hb i))
      (fun i => hc i p hp e he)
  · intro p hp e x w B hw hB h
    rw [← one_mul B]
    exact basis_bound_fin e b c x hw hB zero_le_one (fun i => h _ (hb i))
      (fun i => hc' i p hp (padRes K e))
  · intro e x w B hw hB h
    rw [exp_add, mul_assoc]
    refine (basis_bound_arch e b c x hw (exp_pos _).le (fun i => h _ (hb i))
      (fun i => hc'' i (e.toRingHom.comp K.val.toRingHom))).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) (by positivity)

end OAI.NumberTheory.ShaFiniteness
