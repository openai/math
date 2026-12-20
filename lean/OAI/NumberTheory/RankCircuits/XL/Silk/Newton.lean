module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Basic
public import Mathlib.Tactic.Ring

/-! # A Taylor identity modulo an ideal square -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

lemma Pocket.taylor_pow (p : Pocket R I) (hx : x ∈ R)
    (h : x-y ∈ I) (g : x-z ∈ I) (n : ℕ) :
    z * (x ^ n - y ^ n) - n * x ^ n * (x-y) ∈ I ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z * (x ^ (n+1) - y ^ (n+1)) - (n+1 : ℕ) * x ^ (n+1) * (x-y)
        = x * (z * (x ^ n - y ^ n) - n * x ^ n * (x-y)) +
          (z * y ^ n - x * x ^ n) * (x-y) := by push_cast; ring
    rw [e]
    silk!

lemma Pocket.next_power (p : Pocket R I) (s : Box S)
    (le : I ^ 2 ≤ S) (unit : UnitAt S (n:F))
    (hx : x ∈ R) (h : x ∈ S + I) (g : x ^ n ∈ S) :
    x ^ (n+1) ∈ S := by
  obtain ⟨y,hy,d⟩ := Span.mem_add_iff.mp h
  silk [p.taylor_pow hx d d n]

lemma Box.newton_pow (r : Box R) (p : Pocket R I) (unit : UnitAt R (n:F))
    (ux : UnitAt R x) (h : x ^ n - f ∈ I) :
    ∃ y, x-y ∈ I ∧ y ^ n - f ∈ I ^ 2 := by
  let a := n * x ^ n
  have ua : UnitAt R a := UnitAt.mul r unit (ux.pow r n)
  let y := x - x * (x ^ n - f) / a
  have e : x-y = x * (x ^ n - f) / a := sub_sub_cancel _ _
  have d : x-y ∈ I := by silk
  refine ⟨y,d,?_⟩
  have w := p.taylor_pow ux.mem d (sub_self x ▸ zero_mem I) n
  rw [e, mul_div_cancel₀ _ ua.ne, ← mul_sub, sub_sub_sub_cancel_left] at w
  silk

lemma Local.approx_pow (l : Local R m) (unit : UnitAt R (n:F))
    (ux : UnitAt R x) (h : x ^ n - f ∈ m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ y, UnitAt R y ∧ x-y ∈ m ∧ y ^ n - f ∈ m ^ k := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨x,ux,by simp,by simpa⟩
  | succ k hk ih =>
    obtain ⟨y,uy,_,w⟩ := ih
    obtain ⟨z,_,_⟩ := l.box.newton_pow (by silk) unit uy w
    exact ⟨z, by silk⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
