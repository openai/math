module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Routes
public import OAI.NumberTheory.RankCircuits.LT.Amp.Restrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Amp

section
open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T4Space G]

lemma left_stab_compact_bound {A : Amp G} (h : A ≠ 0) :
    ∃ s : Set G, IsCompact s ∧ ∀ x, point x * A = A → x ∈ s := by
  obtain ⟨k,hk,u⟩ := A.exists_within
  refine ⟨k * k⁻¹, hk.mul hk.inv, fun x hx => ?_⟩
  have v : A.Within (({x} : Set G) * k) := hx ▸ (within_point _).mul u
  have uv := u.inter v hk.isClosed (isCompact_singleton.mul hk).isClosed
  have ex : (k ∩ (({x} : Set G) * k)).Nonempty := by
    by_contra hn
    apply h
    ext f hf
    rw [zero_apply, ← A.eval_zero]
    exact uv hf continuous_const fun y hy => (hn ⟨y,hy⟩).elim
  obtain ⟨_,hz,_,rfl,y,hy,rfl⟩ := ex
  exact ⟨_,hz,y⁻¹,by simpa,mul_inv_cancel_right ..⟩

lemma left_stab_unit {A : Amp G} (h : A ≠ 0) (f : G → ℝ) (hc : Continuous f)
    (mul : ∀ x y, f (x*y) = f x * f y) (one : f 1 = 1) (pos : ∀ x, 0 ≤ f x)
    {x} (hx : point x * A = A) : f x = 1 := by
  obtain ⟨k,hk,u⟩ := left_stab_compact_bound h
  obtain ⟨b,hb⟩ := (hk.image hc).bddAbove
  have bound (y : G) (hy : point y * A = A) : f y ≤ 1 := by
    by_contra! ey
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b ey
    have step (i : ℕ) : point (y^i) * A = A ∧ f (y^i) = f y^i := by
      induction i with
      | zero => rw [pow_zero, pow_zero, point_one, one_mul, one]; exact ⟨rfl,rfl⟩
      | succ i ih =>
        rw [pow_succ, point_mul, mul, pow_succ, ih.2, mul_assoc, hy, ih.1]
        exact ⟨rfl,rfl⟩
    exact hn.not_ge (hb ⟨_, u _ (step n).1, (step n).2⟩)
  refine (bound x hx).antisymm ?_
  rw [← one, ← mul_inv_cancel x, mul]
  refine mul_le_of_le_one_right (pos _) (bound _ ?_)
  have := congrArg (point x⁻¹ * ·) hx
  rwa [← mul_assoc, ← point_mul, inv_mul_cancel, point_one, one_mul, eq_comm] at this

end
open GL2

lemma diagA_stab_unit {K : Type} [Field K] [NumberField K] {W : Amp (GL2 (Ade K))}
    (h : W ≠ 0) {t : (Ade K)ˣ} (ht : point (diagA t) * W = W) (v : Place K) :
    ‖v.read (t : Ade K)‖ = 1 := by
  have := left_stab_unit h (fun g => ‖v.read (det g)‖) (by fun_prop)
    (by intros; simp) (by simp) (fun _ => norm_nonneg _) ht
  simpa using this

end Amp

end OAI.NumberTheory.RankCircuits.LT
