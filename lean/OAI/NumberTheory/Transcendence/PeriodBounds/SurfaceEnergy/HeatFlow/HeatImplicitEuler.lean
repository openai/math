module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Implicit Euler steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric
open scoped unitInterval Topology

variable {Q : Type*} [MetricSpace Q] [Space Q]

/-- Lower semicontinuous convex nonnegative cost with possibly proper domain. -/
structure ConvexCost (Q : Type*) [MetricSpace Q] [Space Q] where
  dom : Set Q
  val : Q → ℝ
  pos (x : Q) : 0 ≤ val x
  convex : Geoconvex dom
  jensen ⦃x y : Q⦄ (hx : x ∈ dom) (hy : y ∈ dom) (t : I) :
    val (chord x y t) ≤ (1 - (t : ℝ)) * val x + t * val y
  epi : IsClosed {p : Q × ℝ | p.1 ∈ dom ∧ val p.1 ≤ p.2}

namespace ConvexCost

variable (F : ConvexCost Q)

/-- Penalized functional, step size τ, previous x. -/
def obj (τ : ℝ) (x y : Q) : ℝ :=
  2 * τ * F.val y + dist x y ^ 2

lemma obj_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (x y : Q) : 0 ≤ F.obj τ x y :=
  add_nonneg (mul_nonneg (by positivity) (F.pos y)) (sq_nonneg _)

lemma quad {τ : ℝ} (hτ : 0 ≤ τ) (x : Q) :
    Quad F.dom (F.obj τ x) := by
  intro a ha b hb t
  unfold obj
  linear_combination 2 * τ * F.jensen ha hb t + cn a b t x

lemma closed {τ : ℝ} (hτ : 0 < τ) (x : Q) (r : ℝ) :
    IsClosed {y ∈ F.dom | F.obj τ x y ≤ r} := by
  have hc : Continuous (fun y => (y, (r - dist x y ^ 2) / (2 * τ))) := by fun_prop
  simpa [Set.preimage, le_div_iff₀' (show 0 < 2 * τ by positivity), le_sub_iff_add_le, obj] using
    F.epi.preimage hc

/-- Proximal minimizer (positive step size). -/
def prox (τ : ℝ) (x : Q) : Q :=
  haveI : Nonempty Q := ⟨x⟩
  Classical.epsilon fun y => y ∈ F.dom ∧ IsMinOn (F.obj τ x) F.dom y

/-- Implicit Euler iterates. -/
def grid (τ : ℝ) (x : Q) (n : ℕ) : Q :=
  (F.prox τ)^[n] x

variable [CompleteSpace Q] {τ : ℝ} {x : Q}

lemma spec (hτ : 0 < τ) (hne : F.dom.Nonempty) (x : Q) :
    F.prox τ x ∈ F.dom ∧ IsMinOn (F.obj τ x) F.dom (F.prox τ x) := by
  refine Classical.epsilon_spec (p := fun y => y ∈ F.dom ∧ IsMinOn _ F.dom y) ?_
  obtain ⟨z,hz⟩ := hne
  let r := F.obj τ x z
  let s := {y ∈ F.dom | F.obj τ x y ≤ r}
  have q : Quad s (F.obj τ x) := fun _ ha _ hb => F.quad hτ.le x ha.1 hb.1
  have cv : Geoconvex s := by
    intro a ha b hb t
    refine ⟨F.convex ha.1 hb.1 t, (q ha hb t).trans ?_⟩
    have t₁ := t.2.1
    have t₂ := sub_nonneg.mpr t.2.2
    refine (sub_le_self _ (by positivity)).trans ?_
    linear_combination (1 - (t : ℝ)) * ha.2 + (t : ℝ) * hb.2
  obtain ⟨a,ha,hm⟩ := q.exists_min cv (F.closed hτ x r).isComplete ⟨z,hz,le_rfl⟩
    ⟨0, by rintro _ ⟨y,-,rfl⟩; exact F.obj_nonneg hτ.le _ _⟩ fun t => by
      rw [show {y ∈ s | F.obj τ x y ≤ t} = {y ∈ F.dom | F.obj τ x y ≤ min r t} by
        ext y; simp [s,and_assoc]]
      exact F.closed hτ x _
  refine ⟨a,ha.1, fun y hy => ?_⟩
  by_cases h : F.obj τ x y ≤ r
  · exact hm ⟨hy,h⟩
  · exact ha.2.trans (le_of_not_ge h)

lemma optimal (hτ : 0 < τ) (x : Q) {y : Q} (hy : y ∈ F.dom) :
    F.obj τ x (F.prox τ x) + dist (F.prox τ x) y ^ 2 ≤ F.obj τ x y :=
  let e := F.spec hτ ⟨_,hy⟩ x
  (F.quad hτ.le x).variance F.convex e.1 e.2 hy

omit [CompleteSpace Q] in
@[simp] lemma grid_zero : F.grid τ x 0 = x := rfl

omit [CompleteSpace Q] in
lemma grid_succ (n : ℕ) : F.grid τ x (n+1) = F.prox τ (F.grid τ x n) :=
  Function.iterate_succ_apply' _ _ _

variable (hτ : 0 < τ) (hx : x ∈ F.dom)
include hτ hx

lemma mem (n : ℕ) : F.grid τ x n ∈ F.dom := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [grid_succ]; exact (F.spec hτ ⟨_,ih⟩ _).1

omit hx in
lemma step {y : Q} (hy : y ∈ F.dom) (n : ℕ) :
    dist (F.grid τ x (n+1)) y ^ 2 ≤ dist (F.grid τ x n) y ^ 2 +
      2 * τ * (F.val y - F.val (F.grid τ x (n+1))) := by
  rw [grid_succ]
  have h := F.optimal hτ (F.grid τ x n) hy
  unfold obj at h
  linear_combination h + sq_nonneg (dist (F.grid τ x n) (F.prox τ (F.grid τ x n)))

lemma anti : Antitone (fun n => F.val (F.grid τ x n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (sq_nonneg _).trans (F.step (x := x) hτ (F.mem hτ hx n) n)
  simpa [mul_nonneg_iff_of_pos_left (show 0 < 2 * τ by positivity)] using h

lemma bound (n : ℕ) : F.val (F.grid τ x n) ≤ F.val x :=
  F.anti hτ hx (Nat.zero_le n)

lemma interval {y : Q} (hy : y ∈ F.dom) {i j : ℕ} (h : i ≤ j) :
    dist (F.grid τ x j) y ^ 2 ≤ dist (F.grid τ x i) y ^ 2 +
      2 * (j * τ - i * τ) * (F.val y - F.val (F.grid τ x j)) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have a := sub_nonneg.mpr (show (i:ℝ) ≤ j by exact_mod_cast h)
    push_cast
    linear_combination F.step (x := x) hτ hy j + ih +
      2 * (j - (i:ℝ)) * τ * F.anti hτ hx (Nat.le_succ j)

lemma displacement (i : ℕ) :
    (dist (F.grid τ x i) x ^ 2)^2 ≤ (2 * F.val x)^2 * (i * τ)^2 := by
  rw [← mul_pow]
  have h := F.interval hτ hx hx (Nat.zero_le i)
  simp only [grid_zero,dist_self, Nat.cast_zero] at h
  apply pow_le_pow_left₀ (sq_nonneg _)
  linear_combination h + 2 * i * τ * F.pos (F.grid τ x i)

omit hτ hx in
private lemma couple {d a b s t e : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : 0 ≤ d)
    (ha : d ≤ a + 2 * s * e) (hb : d ≤ b + 2 * t * (-e)) :
    (t+s)*d^2 ≤ t*a^2 + s*b^2 := by
  linear_combination 2*t*d*ha + 2*s*d*hb + t*sq_nonneg (d-a) + s*sq_nonneg (d-b)

omit hτ hx in
private lemma clock (s t u v : ℝ) :
    t * ((u - (v+t))^2 + u*s + (v+t)*t) + s * ((u+s - v)^2 + (u+s)*s + v*t) =
      (t+s) * ((u+s - (v+t))^2 + (u+s)*s + (v+t)*t) := by ring

lemma compare {σ' : ℝ} (hσ : 0 < σ') (i j : ℕ) :
    (dist (F.grid τ x i) (F.grid σ' x j) ^ 2)^2 ≤ (2 * F.val x)^2 *
      ((i * τ - j * σ')^2 + (i * τ)*τ + (j * σ')*σ') := by
  induction i generalizing j with
  | zero =>
    rw [grid_zero,dist_comm]
    simp
    exact (F.displacement hσ hx j).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  | succ i hi =>
    induction j with
    | zero =>
      simp only [grid_zero,Nat.cast_zero,zero_mul,sub_zero,add_zero]
      exact (F.displacement hτ hx _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
    | succ j hj =>
      have b := F.step (x := x) hσ (F.mem hτ hx (i+1)) j
      rw [dist_comm,dist_comm (F.grid σ' x j)] at b
      apply le_of_mul_le_mul_left _ (add_pos hσ hτ)
      refine ((couple hτ hσ (sq_nonneg _) (F.step (x := x) hτ (F.mem hσ hx (j+1)) i) ?_).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hi _) hσ.le)
          (mul_le_mul_of_nonneg_left hj hτ.le))).trans_eq ?_
      · rwa [neg_sub]
      · rw [mul_left_comm σ', mul_left_comm τ ((2 * F.val x)^2),
          ← mul_add,mul_left_comm (σ' + τ)]
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul (j:ℝ),add_mul (i:ℝ),one_mul,one_mul,clock]

end ConvexCost
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
