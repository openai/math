module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.Detection
import OAI.NumberTheory.Transcendence.Modularity.Volume.Det
import OAI.NumberTheory.Transcendence.Shared.Rank
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Volume: assembly of Height

Take the full box with a mixed-weight Sturm cutoff. Find a nonsingular
minor (Shared.Rank) containing all rows. Galois permutes the rows; hence
the determinant has controlled valuation by its small archimedean norm.
Project to the desired rows without further loss by ultrametric Laplace.
-/

namespace OAI.NumberTheory.Transcendence.Modularity.Volume

open Matrix MixedTate.Modular.Weight

noncomputable section

variable {D N : ℕ}

private lemma cutoff_bound (p : Nat.Primes) (C m k : ℕ) :
    ∃ K : ℕ, ∀ x D : ℕ, 0 < x → D = x ^ m →
      (C : ℝ) * ((D:ℝ)+1)^k ≤ (p.val : ℝ)^(K*x) := by
  refine ⟨C+(1+m)*k, fun x D hx he => ?_⟩
  norm_cast
  have hpow (n : ℕ) : n ≤ p.val ^ n :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left p.property.two_le _)
  rw [add_mul, pow_add, mul_right_comm (1+m), pow_mul _ _ k]
  apply Nat.mul_le_mul
  · exact (hpow C).trans (Nat.pow_le_pow_right p.property.pos (Nat.le_mul_of_pos_right _ hx))
  apply Nat.pow_le_pow_left
  rw [add_mul, one_mul, pow_add, mul_comm m, pow_mul, he]
  have h : 2 ≤ p.val ^ x :=
    p.property.two_le.trans (Nat.le_self_pow (by omega) _)
  exact (show x^m+1 ≤ 2*x^m by have hpos : 0 < x^m := pow_pos hx _; omega).trans
    (Nat.mul_le_mul h (Nat.pow_le_pow_left (hpow x) _))

private lemma matrix_bound (p : Nat.Primes) (C F m N : ℕ) :
    ∃ B : ℕ, ∀ x D : ℕ, 0 < x → D = x ^ m →
      ∀ [Fintype (Entry.box D N)] [DecidableEq (Entry.box D N)],
        Fintype.card (Entry.box D N) ≤ F * (D+1)^3 →
        ∀ s : Entry.box D N → ℕ, (∀ j, s j ≤ C * (D+1)^8) →
          ‖(of (fun (e : Entry.box D N) j => e.val.a (s j))).det‖ ≤
            (p.val : ℝ)^(B * D^3 * D * x) := by
  obtain ⟨K, hK⟩ := cutoff_bound p C m 8
  obtain ⟨L, hL⟩ := cutoff_bound p F m 3
  refine ⟨(L + K*4) * F * 8, fun x D hx hD _ _ hcard s hs => ?_⟩
  let t := Fintype.card (Entry.box D N)
  have d : 0 < D := by rw [hD]; positivity
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.pos
  have ht : (t : ℝ) ≤ (p.val : ℝ)^(L*x) := by
    apply le_trans _ (hL x D hx hD)
    exact_mod_cast hcard
  have ha (e j : Entry.box D N) :
      ‖e.val.a (s j)‖ ≤ (p.val : ℝ)^(K*x*(4*D)) := by
    rw [Entry.a, norm_mul, norm_pow, Complex.norm_natCast]
    apply le_trans (mul_le_mul_of_nonneg_left (e.val.f.norm_a_le _) (by positivity))
    rw [← pow_add, pow_mul]
    apply le_trans _ (pow_le_pow_right₀ (one_le_pow₀ hp)
      (show e.val.i + (e.val.m+2) ≤ 4*D by have := e.property.1; have := e.property.2.1; omega))
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (hK x D hx hD)
    exact_mod_cast hs j
  apply le_trans (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) ha)
  rw [nsmul_eq_mul]
  calc
    _ ≤ ((p.val : ℝ)^(L*x))^t * ((p.val : ℝ)^(K*x*(4*D)))^t := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply le_trans _ (pow_le_pow_left₀ (by positivity) ht _)
      exact_mod_cast Nat.factorial_le_pow _
    _ ≤ _ := by
      rw [← mul_pow, ← pow_add, ← pow_mul]
      apply pow_le_pow_right₀ hp
      calc
        _ ≤ (L*x*D + K*x*(4*D)) * (F * (2*D)^3) :=
          Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ d) _)
            (hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
        _ = _ := by ring

private abbrev Eligible (N D C n : ℕ) : Prop := 0 < n ∧ n.Coprime N ∧ n ≤ C * (D+1)^8

private lemma nonsingular [Fintype (Entry.box D N)] [DecidableEq (Entry.box D N)] (C : ℕ)
    (h : LinearIndependent ℂ (fun (e : Entry.box D N)
        (n : {n // Eligible N D C n}) => e.val.a n)) :
    ∃ s : Entry.box D N → ℕ, (∀ j, Eligible N D C (s j)) ∧
      (of (fun (e : Entry.box D N) j => e.val.a (s j))).det ≠ 0 := by
  have fin : {n | Eligible N D C n}.Finite :=
    (Set.finite_Iic _).subset (fun _ h => h.2.2)
  let : Fintype {n // Eligible N D C n} := fin.fintype
  let A := of (fun (e : Entry.box D N) (n : {n // Eligible N D C n}) => e.val.a n)
  have hr : A.rank = Fintype.card (Entry.box D N) := A.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp h).symm
  obtain ⟨c, hc⟩ := A.exists_independent_cols hr.ge
  exact ⟨fun j => (c j).val, fun j => (c j).property,
    (A.det_submatrix_ne_zero_iff hr id c).mpr ⟨h, hc⟩⟩

private def wall [Theory] (σ : Gal(ℂ/ℚ)) : Equiv.Perm (Entry.box D N) :=
  (Entry.galPerm σ).subtypeEquiv fun e => by
    change _ ↔ e.m ≤ D ∧ e.i ≤ D ∧ (e.gal σ).f.level ∣ N
    rw [Entry.gal_level]
    exact Iff.rfl

private theorem result [Theory] [Coeff] [Classicality.Detection]
    (p : Nat.Primes) (N m : ℕ) [NeZero N] :
    ∃ B : ℕ, ∀ x D : ℕ, 0 < x → D = x ^ m →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (e : I → Entry), Function.Injective e →
        (∀ i, e i ∈ Entry.box D N) →
        ∃ n : I → ℕ, (∀ i, 0 < n i ∧ (n i).Coprime N) ∧
          1 ≤ ‖(of (fun i j => (ιp p).symm ((e i).a (n j)))).det‖ *
            (p.val : ℝ)^(B * D^3 * D * x) := by
  classical
  obtain ⟨F, hF⟩ := count_box N
  obtain ⟨C, hC⟩ := box_linearIndependent N
  obtain ⟨B, hB⟩ := matrix_bound p C F m N
  refine ⟨B, ?_⟩
  intro x D hx hd I _ _ e he hb
  let := (hF D).1.fintype
  obtain ⟨s, hs, hne⟩ := nonsingular C (hC D)
  let A := of (fun (e : Entry.box D N) j => e.val.a (s j))
  have hi : ∀ i j, IsIntegral ℤ (A i j) := fun _ _ => Entry.isIntegral_a _ _
  have hlow := det_lower p A hne hi fun σ => ⟨wall σ, fun i j => (i.val.gal_a σ _).symm⟩
  let r (i : I) : Entry.box D N := ⟨e i, hb i⟩
  obtain ⟨c, hc⟩ := minor_le (A.map (ιp p).symm)
    (fun i j => norm_le_one_of_integral p (hi i j)) r
    (fun _ _ h => he (congrArg Subtype.val h))
  have ha := hB x D hx hd (by rw [Set.fintypeCard_eq_ncard]; exact (hF D).2)
    s (fun j => (hs j).2.2)
  exact ⟨s ∘ c, fun j => ⟨(hs (c j)).1, (hs (c j)).2.1⟩,
    hlow.trans (mul_le_mul hc ha (norm_nonneg _) (norm_nonneg _))⟩

public theorem Height.assemblyStep [Theory] [Coeff] [Classicality.Detection] : Height where
  count := count_box
  det p N := result p N 10000

end
end OAI.NumberTheory.Transcendence.Modularity.Volume
