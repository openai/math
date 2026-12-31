module

public import OAI.NumberTheory.Langlands.Tilt.PerfectoidCore

import OAI.NumberTheory.Langlands.Tilt.Promote
import Mathlib.Analysis.Normed.Group.Seminorm

/-!
# Ring structure on the tilt

For addition, promote the approximately-compatible sequence of sums. For
the ring laws, use uniqueness of promotion, and work modulo relative
error `p⁻¹` (relative to bounds on inputs).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]

namespace Construction

open ArithmeticGeometry.Langlands.PadicAlg IsUltrametricDist

private def BallRadius (p : ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ r n) ∧ (∀ n, r (n+1) ^ p = r n)

variable {r s : ℕ → ℝ}

omit [Fact p.Prime] in
private theorem BallRadius.max (hr : BallRadius p r) (hs : BallRadius p s) :
    BallRadius p (fun n => max (r n) (s n)) := by
  refine ⟨fun n => (hr.1 _).trans (le_max_left _ _), fun n => ?_⟩
  dsimp only
  rw [← hr.2 n, ← hs.2 n]
  rcases le_total (r (n+1)) (s (n+1)) with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (hr.1 _) h p)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (hs.1 _) h p)]

omit [IsUltrametricDist A] [NormOneClass A] [CompleteSpace A] in
private theorem radius (x : Tilt p A) : BallRadius p (fun n => ‖x.val n‖) :=
  ⟨fun _ => norm_nonneg _, fun _ => by rw [← norm_pow_eq, val_pow_p]⟩


/-- Congruence of the tilt element to raw coordinates on the ball of radius `r`. -/
private structure Rep (r : ℕ → ℝ) (x : Tilt p A) (u : ℕ → A) : Prop where
  le (n : ℕ) : ‖u n‖ ≤ r n
  err (n : ℕ) : ‖x.val n - u n‖ ≤ (p : ℝ)⁻¹ * r n

private theorem exists_add (x y : Tilt p A) :
    ∃ z : Tilt p A, Rep (fun n => max ‖x.val n‖ ‖y.val n‖) z
      (fun n => x.val n + y.val n) := by
  have hr := (radius x).max (radius y)
  refine (exists_approx hr.2 (fun n => norm_add_le_max (x.val n) (y.val n)) ?_).imp
    (fun _ h => ⟨fun _ => norm_add_le_max _ _, h⟩)
  intro n
  have h := norm_add_pow_sub_le p (le_max_left ‖x.val (n+1)‖ ‖y.val (n+1)‖)
    (le_max_right _ _)
  rwa [val_pow_p, val_pow_p, hr.2] at h

local instance : Add (Tilt p A) := ⟨fun x y => (exists_add x y).choose⟩
local instance : Zero (Tilt p A) := ⟨⟨fun _ => 0, fun _ => zero_pow (Fact.out : p.Prime).ne_zero⟩⟩
local instance : One (Tilt p A) := ⟨⟨fun _ => 1, fun _ => one_pow _⟩⟩
local instance : Mul (Tilt p A) := ⟨fun x y => ⟨fun n => x.val n * y.val n,
  fun _ => by rw [mul_pow, val_pow_p, val_pow_p]⟩⟩

private lemma rep_add (x y : Tilt p A) :
    Rep (fun n => max ‖x.val n‖ ‖y.val n‖) (x+y)
      (fun n => x.val n + y.val n) :=
  (exists_add x y).choose_spec

variable {x y : Tilt p A} {u v : ℕ → A}

omit [NormOneClass A] [NormPowClass A] [CompleteSpace A] in
private theorem Rep.bound (h : Rep r x u) (n : ℕ) : ‖x.val n‖ ≤ r n := by
  rw [← sub_add_cancel (x.val n) (u n)]
  refine (norm_add_le_max _ _).trans (max_le ((h.err _).trans ?_) (h.le _))
  exact mul_le_of_le_one_left ((norm_nonneg _).trans (h.le n)) (pinv_lt_one p).le

private theorem Rep.add (h : Rep r x u) (g : Rep r y v) :
    Rep r (x+y) (fun n => u n + v n) where
  le n := (norm_add_le_max _ _).trans (max_le (h.le n) (g.le n))
  err n := by
    rw [← sub_add_sub_cancel ((x+y).val n) (x.val n + y.val n)]
    refine (norm_add_le_max _ _).trans (max_le (((rep_add x y).err _).trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (max_le (h.bound n) (g.bound n)) (inv_pos_real p).le
    · rw [add_sub_add_comm]
      exact (norm_add_le_max _ _).trans (max_le (h.err _) (g.err _))

omit [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] in
private theorem same (hx : ∀ n, ‖x.val n‖ ≤ r n) : Rep r x x.val :=
  ⟨hx, fun n => by have := (norm_nonneg _).trans (hx n); simp; positivity⟩

omit [NormPowClass A] [CompleteSpace A] in
private theorem unique (hr : BallRadius p r) (hx : Rep r x u) (hy : Rep r y v)
    (h : ∀ n, u n = v n) : x = y := by
  obtain rfl := funext h
  ext n
  exact tendsto_nhds_unique (tendsto_of_approx hr.2 hx.le hx.err n)
    (tendsto_of_approx hr.2 hy.le hy.err n)

private theorem lim (x y : Tilt p A) (n : ℕ) :
    Tendsto (fun k => (x.val (n+k) + y.val (n+k)) ^ p^k) atTop (𝓝 ((x+y).val n)) :=
  tendsto_of_approx ((radius x).max (radius y)).2 (rep_add x y).le (rep_add x y).err n

private theorem comm (x y : Tilt p A) : x+y = y+x := by
  ext n
  refine tendsto_nhds_unique (lim x y n) ((lim y x n).congr ?_)
  exact fun _ => by rw [add_comm]

private theorem plus_zero (x : Tilt p A) : x + 0 = x := by
  ext n
  refine tendsto_nhds_unique (lim x 0 n) (tendsto_const_nhds.congr ?_)
  exact fun _ => by
    change _ = (x.val _ + 0)^_
    rw [add_zero, val_pow_p_pow]

local instance addMonoid : AddCommMonoid (Tilt p A) where
  add_assoc x y z := by
    let R n := max ‖x.val n‖ (max ‖y.val n‖ ‖z.val n‖)
    have hx : Rep R x x.val := same fun _ => le_max_left _ _
    have hy : Rep R y y.val := same fun _ => le_max_of_le_right (le_max_left _ _)
    have hz : Rep R z z.val := same fun _ => le_max_of_le_right (le_max_right _ _)
    exact unique ((radius x).max ((radius y).max (radius z)))
      ((hx.add hy).add hz) (hx.add (hy.add hz)) fun _ => add_assoc _ _ _
  add_comm := comm
  add_zero := plus_zero
  zero_add x := (comm 0 x).trans (plus_zero x)
  nsmul := nsmulRec

private lemma rep_nsmul (m : ℕ) (x : Tilt p A) :
    Rep (fun n => ‖x.val n‖) (m • x) (fun n => m • x.val n) := by
  induction m with
  | zero =>
    simp only [zero_smul]
    apply same (x := (0 : Tilt p A))
    intro n
    exact (norm_zero (E := A)).trans_le (norm_nonneg _)
  | succ m ih =>
    simp only [succ_nsmul]
    exact ih.add (same fun _ => le_rfl)

private lemma p_smul (x : Tilt p A) : p • x = 0 := by
  refine unique (radius x) (rep_nsmul p x)
    ⟨(rep_nsmul p x).le, fun n => ?_⟩ (fun _ => rfl)
  change ‖0 - p • x.val n‖ ≤ (p : ℝ)⁻¹ * ‖x.val n‖
  rw [zero_sub, norm_neg, nsmul_eq_mul, norm_p_mul]

local instance : Neg (Tilt p A) := ⟨fun x => (p-1) • x⟩

local instance addGroup : AddCommGroup (Tilt p A) where
  __ := addMonoid
  neg_add_cancel x := by
    change (p-1) • x + x = 0
    rw [← succ_nsmul, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, p_smul]
  zsmul := zsmulRec

private lemma distrib (x y z : Tilt p A) : x * (y+z) = x*y + x*z := by
  ext n
  refine tendsto_nhds_unique (((lim y z n).const_mul (x.val n)).congr ?_)
    (lim (x*y) (x*z) n)
  intro k
  change _ = (x.val _ * y.val _ + x.val _ * z.val _)^_
  rw [← mul_add, mul_pow, val_pow_p_pow]

omit [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] in
private lemma m_comm (x y : Tilt p A) : x*y = y*x :=
  ext fun n => mul_comm (x.val n) (y.val n)

local instance ring : CommRing (Tilt p A) where
  __ := addGroup
  mul_assoc x y z := ext fun n => mul_assoc (x.val n) (y.val n) (z.val n)
  mul_comm := m_comm
  one_mul x := ext fun n => one_mul (x.val n)
  mul_one x := ext fun n => mul_one (x.val n)
  zero_mul x := ext fun n => zero_mul (x.val n)
  mul_zero x := ext fun n => mul_zero (x.val n)
  left_distrib := distrib
  right_distrib x y z := by rw [m_comm, distrib, m_comm z x, m_comm z y]

private def norm : AddGroupNorm (Tilt p A) where
  toFun x := ‖x.val 0‖
  map_zero' := norm_zero (E := A)
  add_le' x y := ((rep_add x y).bound 0).trans
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  neg' x := by
    have h (z : Tilt p A) : ‖(-z).val 0‖ ≤ ‖z.val 0‖ := (rep_nsmul (p-1) z).bound 0
    exact (h x).antisymm (by simpa using h (-x))
  eq_zero_of_map_eq_zero' x hx := by
    ext n
    rw [← val_pow_p_pow x n, zero_add, norm_pow_eq] at hx
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)

local instance normed : NormedCommRing (Tilt p A) where
  __ := ring
  __ := norm.toNormedAddCommGroup
  norm_mul_le x y := norm_mul_le (x.val 0) (y.val 0)

private theorem char : CharP (Tilt p A) p := by
  let : NormOneClass (Tilt p A) := ⟨norm_one (α := A)⟩
  let : Nontrivial (Tilt p A) := NormOneClass.nontrivial
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  simpa using p_smul (1 : Tilt p A)

private theorem exists_data : Nonempty (Data p A) :=
  ⟨{ ring := normed
     ultra := isUltrametricDist_of_forall_norm_add_le_max_norm
       (fun x y => (rep_add x y).bound 0)
     char := char
     zero := fun _ => rfl
     one := fun _ => rfl
     mul := fun _ _ _ => rfl
     norm := fun _ => rfl
     add := fun x y => (rep_add x y).err
     lim := lim }⟩

end Construction

variable (p A) in
public opaque data : Data p A := Classical.choice Construction.exists_data

public section

instance instNormedCommRing : NormedCommRing (Tilt p A) := (data p A).ring
instance : IsUltrametricDist (Tilt p A) := (data p A).ultra
instance : CharP (Tilt p A) p := (data p A).char

@[simp] lemma val_zero (n : ℕ) : (0 : Tilt p A).val n = 0 := (data p A).zero n
@[simp] lemma val_one (n : ℕ) : (1 : Tilt p A).val n = 1 := (data p A).one n
@[simp] lemma val_mul (x y : Tilt p A) (n : ℕ) :
    (x*y).val n = x.val n * y.val n :=
  (data p A).mul x y n

@[simp] lemma norm_val_zero (x : Tilt p A) : ‖x.val 0‖ = ‖x‖ := (data p A).norm x

lemma norm_val_add_sub_le (x y : Tilt p A) (n : ℕ) :
    ‖(x+y).val n - (x.val n + y.val n)‖ ≤ (p : ℝ)⁻¹ * max ‖x.val n‖ ‖y.val n‖ :=
  (data p A).add x y n

lemma tendsto_pow_add (x y : Tilt p A) (n : ℕ) :
    Tendsto (fun k => (x.val (n+k) + y.val (n+k)) ^ (p^k)) atTop (𝓝 ((x+y).val n)) :=
  (data p A).lim x y n

@[simp]
lemma val_pow (x : Tilt p A) (m n : ℕ) : (x ^ m).val n = x.val n ^ m := by
  induction m <;> simp_all [pow_succ]

instance : NormOneClass (Tilt p A) := ⟨by rw [← norm_val_zero, val_one, norm_one]⟩
instance : Nontrivial (Tilt p A) := NormOneClass.nontrivial

instance : NormPowClass (Tilt p A) where
  norm_pow_eq x n := by rw [← norm_val_zero, val_pow, norm_pow_eq, norm_val_zero]

/-- The untilt map (multiplicative but not additive). -/
@[expose]
def sharp : Tilt p A →*₀ A where
  toFun x := x.val 0
  map_zero' := val_zero _
  map_one' := val_one _
  map_mul' x y := val_mul x y _

@[simp] lemma norm_sharp (x : Tilt p A) : ‖x.sharp‖ = ‖x‖ := norm_val_zero x

lemma norm_sharp_add_sub_le (x y : Tilt p A) :
    ‖(x+y).sharp - (x.sharp + y.sharp)‖ ≤ (p : ℝ)⁻¹ * max ‖x‖ ‖y‖ := by
  simpa only [norm_val_zero] using! norm_val_add_sub_le x y 0

instance : PerfectRing (Tilt p A) p := by
  constructor
  constructor
  · intro x y h
    ext n
    have t : (x ^ p).val (n+1) = (y ^ p).val (n+1) := congrArg (fun z => z.val (n+1)) h
    simpa only [val_pow, val_pow_p] using t
  · intro x
    refine ⟨⟨fun n => x.val (n+1), fun n => x.val_pow_p (n+1)⟩, ?_⟩
    ext n
    rw [val_pow]
    exact val_pow_p x _

lemma val_ne_zero {x : Tilt p A} (hx : x ≠ 0) (n : ℕ) : x.val n ≠ 0 := by
  intro h
  apply hx
  rw [← norm_eq_zero, ← norm_val_zero, ← val_pow_p_pow _ n, zero_add, h,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), norm_zero]

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

instance instNormedField : NormedField (Tilt p K) where
  __ := (inferInstance : NormedCommRing (Tilt p K))
  inv x := ⟨fun n => (x.val n)⁻¹, fun n => by rw [inv_pow, val_pow_p]⟩

  mul_inv_cancel x hx := by
    ext n
    rw [val_mul, val_one]
    exact mul_inv_cancel₀ (val_ne_zero hx n)
  inv_zero := by ext n; change ((0 : Tilt p K).val n)⁻¹ = _; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  norm_mul x y := by rw [← norm_val_zero, val_mul, norm_mul, norm_val_zero, norm_val_zero]

end
end OAI.NumberTheory.Langlands.Tilt
