module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Mesh
public import OAI.NumberTheory.Langlands.LMS.Pricing.Book.PriceBalance

/-!
# Direct-sum pricing by balancing

Paper 1 Q:balance; Paper 7 wave-gaussian G3.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} [Geometry S]
  {A B : Row C} {x x' : S A} {y y' : S B}

private theorem Near.exchange {u v : S.Orbit} {c} (hu : Near u v c) (hx : Pair x x') :
    Near (S.orbit x * (S.orbit x' * u)) (S.orbit x' * (S.orbit x * v)) c := by
  rw [mul_left_comm (S.orbit x)]
  simpa only [zero_add] using hx.right.near.mul (hx.left.near.mul hu)

private theorem peel {M : Type*} [CommMonoid M] (u x y : M) (k l : ℕ) :
    (u * x) ^ (k + 1) * (u * y) ^ l = u * (x * ((u * x) ^ k * (u * y) ^ l)) := by
  rw [pow_succ', mul_assoc, mul_assoc]

private theorem switch {M : Type*} [CommMonoid M] (u x y : M) (k l : ℕ) :
    x * ((u * x) ^ k * (u * y) ^ (l + 1)) = y * ((u * x) ^ (k + 1) * (u * y) ^ l) := by
  rw [pow_succ, pow_succ]; ac_rfl

/-- Balance copies of a sum against copies of its respective blocks.
In each interior comparison peel one sum; on each branch the corresponding
block can be exchanged across a tensor, leaving a smaller comparison. -/
private theorem mesh (h : A.Same B) (hx : Pair x x') (hy : Pair y y') :
    let u := S.orbit (S.sum h x y)
    let v := S.orbit (S.sum h x' y')
    Recurrence (p h) (q h) fun k l =>
      Near ((u * S.orbit x') ^ k * (u * S.orbit y') ^ l)
        ((v * S.orbit x) ^ k * (v * S.orbit y) ^ l) := by
  intro u v
  have ha := (hx.sum hy h).near
  constructor
  · simp only [pow_zero, mul_one]
    exact ⟨_, fun k => (ha.mul hx.symm.near).pow k⟩
  · simp only [pow_zero, one_mul]
    exact ⟨_, fun l => (ha.mul hy.symm.near).pow l⟩
  · intro k l a b L R
    rw [peel u, peel v]
    refine near_sum_mul h (L.exchange hx) ?_
    rw [switch u, switch v]
    exact R.exchange hy

namespace Book

variable {f : Floor S.Orbit} (Q : Book f)

theorem price_sum (cert : Q.Certificates Near)
    (split : ∀ {A} (m : S A), S.Split m → Q.price (S.orbit m) = 0)
    (h : A.Same B) (hx : Det x) (hy : Det y) :
    Q.price (S.orbit (S.sum h x y)) =
      ↑(p h) * Q.price (S.orbit x) + ↑(q h) * Q.price (S.orbit y) := by
  let x₀ := shift (0 : S A) (rk x)
  let y₀ := shift (0 : S B) (rk y)
  have sx : S.Split x₀ := (.shift (.zero _) _)
  have sy : S.Split y₀ := (.shift (.zero _) _)
  have px : Pair x x₀ := ⟨hx, Geometry.split sx, (Geometry.scalar_rank _).symm⟩
  have py : Pair y y₀ := ⟨hy, Geometry.split sy, (Geometry.scalar_rank _).symm⟩
  have eq := le_antisymm
    (Q.balance cert (ppos h) (qpos h) (pq h) (mesh h px py))
    (Q.balance cert (ppos h) (qpos h) (pq h) (mesh h px.symm py.symm))
  simp only [Q.price_mul, split x₀ sx, split y₀ sy, split _ (sx.sum sy h),
    add_zero, zero_add] at eq
  have hp := EReal.coe_pos.mpr (ppos h)
  have hq := EReal.coe_pos.mpr (qpos h)
  rwa [← EReal.right_distrib_of_nonneg hp.le hq.le, ← EReal.coe_add, pq, EReal.coe_one,
    one_mul] at eq

end Book

end OAI.NumberTheory.Langlands.LMS.Pricing
