module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Haar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : Amp G} {K J : Subgroup G}

lemma Avg.fixed_iff (h : A.Avg K) {f : G → ℂ} (hf : Continuous f) :
    A.act f = f ↔ ∀ g, ∀ k ∈ K, f (g*k) = f g := by
  constructor
  · intro e g k hk
    rw [← e, ← point_act k (A.continuous_act hf), ← mul_act _ _ hf, h.left _ hk]
  · intro e
    funext g
    rw [act_eq]
    calc
      _ = A (fun _ => f g) :=
        h.within (by fun_prop) continuous_const (fun k hk => e g k hk)
      _ = _ := by rw [eval_const, h.mass, one_mul]

lemma Avg.terrace (h : A.Avg K) (h' : B.Avg J)
    (l : J ≤ K) {ι : Type*} [Fintype ι] (r : ι → G)
    (hr : ∀ i, r i ∈ K)
    (cover : ∀ g ∈ K, ∃ i, (r i)⁻¹ * g ∈ J)
    (sep : ∀ i j, (r i)⁻¹ * r j ∈ J → i = j) :
    (Fintype.card ι : ℂ) • A = ∑ i, point (r i) * B := by
  have e (g) (hg : g ∈ K) :
      point g * (∑ i, point (r i) * B) = (∑ i, point (r i) * B) := by
    rw [Finset.mul_sum]
    choose j hj using fun i => cover _ (K.mul_mem hg (hr i))
    have hj' : Function.Injective j := by
      intro i i' hii'
      apply sep
      have := J.mul_mem (J.inv_mem (hj i)) (hj i')
      simpa [hii', mul_assoc] using this
    refine Fintype.sum_bijective j ((Finite.injective_iff_bijective).mp hj') _ _ fun i => ?_
    have := congrArg (point (r (j i)) * ·) (h'.left _ (hj i))
    rw [← mul_assoc, ← point_mul, mul_inv_cancel_left, point_mul, mul_assoc] at this
    exact this
  rw [← h.mul_of_left e, Finset.mul_sum]
  have e' (i : ι) : A * (point (r i) * B) = A := by
    rw [← mul_assoc, h.right _ (hr i)]
    exact h'.mul_of_right fun g hg => h.right g (l hg)
  simp_rw [e', Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

lemma Avg.commutes_normalizing (h : A.Avg K) (x : G)
    (e : ∀ g, x⁻¹ * g * x ∈ K ↔ g ∈ K) : Commute A (point x) := by
  calc
    A * point x = A * point x * A := by
      symm
      apply h.mul_of_right
      intro g hg
      have h' : x * g * x⁻¹ ∈ K := (e _).mp (by simpa [mul_assoc])
      have := congrArg (· * point x) (h.right _ h')
      rw [mul_assoc, ← point_mul, inv_mul_cancel_right, point_mul, ← mul_assoc] at this
      exact this
    _ = point x * A := by
      rw [mul_assoc]
      apply h.mul_of_left
      intro g hg
      have := congrArg (point x * ·) (h.left _ ((e _).mpr hg))
      rw [← mul_assoc, ← point_mul, mul_assoc x⁻¹, mul_inv_cancel_left, point_mul, mul_assoc] at this
      exact this

end Amp

end OAI.NumberTheory.RankCircuits.LT
