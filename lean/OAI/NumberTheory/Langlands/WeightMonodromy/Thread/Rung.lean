module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Link
public import OAI.NumberTheory.Langlands.Tensor.ForkAPI

/-! # The two-ended connector across a matrix -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Matrix Kronecker Classical

variable {K I J L P : Type} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype P]
variable {p : Price Space K} {τ : Tariff K}

def rung (r : ℝ) (x : Sheet Space (I → K)) (M : Matrix J I K)
    (y : Sheet Space (J → K)) : Sheet Space K :=
  connect r (send M x) y

section

variable (r : ℝ) (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) (M : Matrix J I K)

theorem rung_dual : rung r x M y = connect r x (send Mᵀ y) := connect_send ..

theorem rung_one [DecidableEq I] (y : Sheet Space (I → K)) :
    rung r x 1 y = connect r x y := by rw [rung,send_one]

theorem rung_mul (M : Matrix L I K) (N : Matrix J L K) :
    rung r x (N * M) y = connect r (send M x) (send Nᵀ y) := by
  rw [rung,send_mul,connect_send]

theorem rung_shift_left (c : ℝ) :
    rung r (x.shift c) M y = (rung r x M y).shift c := by
  rw [rung_dual,shift_connect_left,rung_dual]

theorem rung_shift_right (c : ℝ) :
    rung r x M (y.shift c) = (rung r x M y).shift c :=
  shift_connect_right ..

theorem rung_tensor (x' : Sheet Space (L → K)) (y' : Sheet Space (P → K)) (N : Matrix P L K) :
    rung r (outer x x') (M ⊗ₖ N) (outer y y') =
      rung r x M y * rung r x' N y' := by
  rw [rung,send_outer,connect_outer]; rfl

theorem rung_minor (i : I → L) (j : J → P) (M : Matrix P L K) :
    rung r (send (wire K i) x) M (send (wire K j) y) = rung r x (M.submatrix j i) y := by
  have e : M.submatrix j i = (wire K j)ᵀ * (M * wire K i) := by
    ext; rw [wire_T_mul_apply,mul_wire_apply]; rfl
  rw [e,rung_mul,send_mul,transpose_transpose,rung]

end

section

variable [SheetAPI] (hp : p.MetricLaw τ) (hz : τ.side = 0)
include hp

theorem cost_rung_zero (r : ℝ) (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    p.cost (rung r x 0 y) = ⊥ := by
  apply cost_dead hp
  simp [rung,connect,send,Sheet.values_zipWith]
  intros; exact Eq.symm ‹_›

include hz

theorem cost_rung_sew (r s : ℝ) (x : Sheet Space (I → K)) (y : Sheet Space (J → K))
    (M : Matrix L I K) (N : Matrix J L K) :
    p.cost (rung (r+s) x (N*M) y) ≤
      p.cost (rung r x M (label 0 id)) +
      p.cost (rung s (label 0 id) N y) := by
  rw [rung_mul,rung,rung_dual]
  exact cost_sew hp hz ..

theorem cost_rung_roll (r : ℝ) (x : Sheet Space (I → K)) (y : Sheet Space (J → K))
    (M : Matrix J I K) :
    p.cost (rung r x M y) = p.cost (rung (-r) y Mᵀ x) := by
  rw [rung_dual,cost_roll_connect hp hz,rung]

end

namespace Link

variable {x : Sheet Space (I → K)} {M : Matrix J I K} {y : Sheet Space (J → K)} {s c}

theorem cost_left (h : Link p s x M y c) (r : ℝ) (N : Matrix L J K)
    (z : Sheet Space (L → K)) :
    p.cost (rung r x (N*M) z) ≤ p.cost (rung r y N z) + c := by
  rw [rung_mul,rung_dual]
  exact h.cost ..

theorem cost_right [SheetAPI] (hp : p.MetricLaw τ) (hz : τ.side = 0)
    (h : Link p s y Mᵀ x c) (r : ℝ) (N : Matrix I L K)
    (z : Sheet Space (L → K)) :
    p.cost (rung r z (M*N) y) ≤ p.cost (rung r z N x) + c := by
  rw [cost_rung_roll hp hz, cost_rung_roll hp hz _ _ _ N, transpose_mul]
  exact h.cost_left ..

end Link

/-- Set of tag locations. -/
def ends (r : ℝ) (s : Finset Space) : Finset Space := s ∪ s.image (pt r 0 + ·)

/-- Exponentiate at width W. -/
def spark (p : Price Space K) (W r : ℝ) (x : Sheet Space (I → K)) (M : Matrix J I K)
    (y : Sheet Space (J → K)) : ENNReal :=
  EReal.exp (p.cost (rung r x M y) / W)

theorem spark_joint (p : Price Space K) (W r : ℝ) (x : Sheet Space (I → K))
    (M : Matrix J I K) (y : Sheet Space (J → K)) :
    spark p W r x M y = p.joint W (fun v w => dotProduct (M *ᵥ v) w) x
      (y.place (pt r 0 + ·)) := by
  rw [spark,rung,connect,send,Sheet.zipWith_map_left]; rfl

/-- Two-by-two estimates (row index = source). -/
structure Flash (a b c d e : ENNReal) : Prop where
  upper : e ≤ a+b+(c+d)
  lower : a+d ≤ e+b
  lower' : a+d ≤ e+c

theorem joint_flash {A B : Type} (law : p.ForkLaw τ)
    {s t : Finset Space} (hs : s.Nonempty) (ht : t.Nonempty)
    {x x' : Sheet Space A} {y y' : Sheet Space B}
    (hx : x.support ⊆ s) (hx' : x'.support ⊆ s)
    (hy : y.support ⊆ t) (hy' : y'.support ⊆ t)
    {W : ℝ} (hw : W = p.width τ (s ∪ t)) (h : 0 < W) (f : A → B → K) :
    Flash (p.joint W f x y) (p.joint W f x y') (p.joint W f x' y) (p.joint W f x' y')
      (p.joint W f (.fork s x x') (.fork t y y')) where
  upper := by
    have l : s ⊆ s ∪ t := Finset.subset_union_left
    have r : t ⊆ s ∪ t := Finset.subset_union_right
    apply (law.left hs l hx hx' ((Sheet.support_fork ht hy hy').trans r) hw h f).trans
    exact add_le_add (law.right ht r (hx.trans l) hy hy' hw h f)
      (law.right ht r (hx'.trans l) hy hy' hw h f)
  lower := law.switch hs ht hx hx' hy hy' hw h f
  lower' := by
    rw [add_comm,Sheet.fork_comm hs hx hx', Sheet.fork_comm ht hy hy']
    exact law.switch hs ht hx' hx hy' hy hw h f

theorem spark_fork {s : Finset Space} (law : p.ForkLaw τ) (hs : s.Nonempty)
    {x x' : Sheet Space (I → K)} {y y' : Sheet Space (J → K)}
    (hx : x.support ⊆ s) (hx' : x'.support ⊆ s)
    (hy : y.support ⊆ s) (hy' : y'.support ⊆ s)
    {r W : ℝ} (hw : W = p.width τ (ends r s)) (h : 0 < W) (M : Matrix J I K) :
    Flash (spark p W r x M y) (spark p W r x M y')
      (spark p W r x' M y) (spark p W r x' M y')
      (spark p W r (.fork s x x') M (.fork s y y')) := by
  simp only [spark_joint,Sheet.place_fork hs hy hy']
  exact joint_flash law hs (hs.image _) hx hx'
    (Sheet.support_place_subset hy _) (Sheet.support_place_subset hy' _) hw h _

theorem spark_minor (p : Price Space K) (W r : ℝ)
    (x : Sheet Space (I → K)) (y : Sheet Space (J → K))
    (i : I → L) (j : J → P) (M : Matrix P L K) :
    spark p W r (send (wire K i) x) M (send (wire K j) y) =
      spark p W r x (M.submatrix j i) y := by
  rw [spark,rung_minor,spark]

variable [ForkAPI] (hp : p.MetricLaw τ) (hz : τ.side = 0)
include hp hz

variable {s : Finset Space} (hs : s.Nonempty)
    {x : Sheet Space (I → K)} {y : Sheet Space (J → K)}
    {x' : Sheet Space (L → K)} {y' : Sheet Space (P → K)}
    (hx : x.support ⊆ s) (hx' : x'.support ⊆ s)
    (hy : y.support ⊆ s) (hy' : y'.support ⊆ s)
    {r W : ℝ} (hw : W = p.width τ (ends r s)) (h : 0 < W)
include h

omit [ForkAPI] hz in
theorem spark_zero [SheetAPI] : spark p W r x 0 y = 0 := by
  rw [spark,cost_rung_zero hp,EReal.bot_div_of_pos_ne_top (by simpa) (by simp), EReal.exp_bot]

include hs hx hx' hy hy' hw

theorem spark_forkSum (M : Matrix (J ⊕ P) (I ⊕ L) K) :
    Flash (spark p W r x (M.submatrix Sum.inl Sum.inl) y)
      (spark p W r x (M.submatrix Sum.inr Sum.inl) y')
      (spark p W r x' (M.submatrix Sum.inl Sum.inr) y)
      (spark p W r x' (M.submatrix Sum.inr Sum.inr) y')
      (spark p W r (forkSum s x x') M (forkSum s y y')) := by
  simp only [←spark_minor,forkSum, send_inl,send_inr]
  exact spark_fork (hp.fork hz) hs (by simpa) (by simpa) (by simpa) (by simpa) hw h M

variable [SheetAPI]

theorem spark_face (M : Matrix (J ⊕ P) (I ⊕ L) K)
    (tri : M.submatrix Sum.inl Sum.inr = 0 ∨ M.submatrix Sum.inr Sum.inl = 0) :
    spark p W r x (M.submatrix Sum.inl Sum.inl) y +
      spark p W r x' (M.submatrix Sum.inr Sum.inr) y' ≤
      spark p W r (forkSum s x x') M (forkSum s y y') := by
  have a := spark_forkSum hp hz hs hx hx' hy hy' hw h M
  rcases tri with t|t
  · simpa only [t,spark_zero hp h,add_zero] using a.lower'
  · simpa only [t,spark_zero hp h,add_zero] using a.lower

theorem spark_sum (M : Matrix J I K) (N : Matrix P L K) :
    spark p W r (forkSum s x x') (Matrix.fromBlocks M 0 0 N) (forkSum s y y') =
      spark p W r x M y + spark p W r x' N y' := by
  have a : Flash (spark p W r x M y) (spark p W r x 0 y')
      (spark p W r x' 0 y) (spark p W r x' N y') _ :=
    spark_forkSum hp hz hs hx hx' hy hy' hw h (Matrix.fromBlocks M 0 0 N)
  rw [spark_zero hp h,spark_zero hp h] at a
  exact le_antisymm (by simpa using a.upper) (by simpa using a.lower)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
