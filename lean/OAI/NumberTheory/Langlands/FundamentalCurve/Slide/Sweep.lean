module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Game

/-!
# Offset sweep

At sweep coordinate z use prices z plus increasing offsets. A block
decreases all prices by a common step, in grade order. The gain on
a step, divided by the step length, records demand in that grade; we
form auxiliary books and energies by integrating this demand.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure Sweep (G : Game E n) where
  k : ℝ  -- half gap
  hk : 0 ≤ k
  s : ℝ  -- half step
  hs : 0 < s

namespace Sweep

variable {G : Game E n} (S : Sweep G) {X : Type*} [TopologicalSpace X]

def ℓ := 2*S.s

lemma pos : 0 < S.ℓ := mul_pos (by norm_num) S.hs

def offset (i : Fin n) := 2*S.k*i.val

lemma offset_bounds (i) : S.offset i ∈ Icc 0 (2*S.k*n) := by
  have := S.hk
  unfold offset
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (by positivity)⟩

lemma gap {i j} (h : i < j) : S.offset i + 2*S.k ≤ S.offset j := by
  unfold offset
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith [S.hk])

def tag (z : ℝ) : Price n := fun i => S.offset i + z

lemma tag_mono (z) : Monotone (S.tag z) := by
  intro i j h
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith [S.hk])) le_rfl

lemma tag_cont : Continuous S.tag := continuous_pi fun _ => continuous_const.add continuous_id

/-- Prices within block. -/
def cut (z : ℝ) (j : Fin (n+1)) : Price n :=
  fun i => S.tag z i + if i.castSucc < j then -S.s else S.s

lemma cut_mono (z j) : Monotone (S.cut z j) := by
  intro i i' h
  refine add_le_add (S.tag_mono z h) ?_
  have : i.castSucc ≤ i'.castSucc := h
  split_ifs <;> first | exact le_rfl | order | linarith [S.hs]

@[fun_prop]
lemma cut_cont {z : X → ℝ} (hz : Continuous z) (j) :
    Continuous (fun x => S.cut (z x) j) := by unfold cut tag; fun_prop

lemma cut_zero (z) : S.cut z 0 = S.tag (z+S.s) := by ext; simp [cut,tag,add_assoc]

lemma cut_last (z) : S.cut z (Fin.last n) = S.tag (z-S.s) := by
  ext; simp [cut,tag,sub_eq_add_neg,add_assoc]

lemma shift_cut (z j t) : shift (S.cut z j) t = S.cut (z+t) j := by
  ext; unfold cut tag shift; ring

lemma cut_before (z) (i : Fin n) : S.cut z i.castSucc i = S.tag z i + S.s := by simp [cut]

lemma cut_after (z) (i : Fin n) : S.cut z i.succ i = S.tag z i - S.s := by
  simp [cut,sub_eq_add_neg]

lemma step (z) (i : Fin n) : Step (S.cut z i.castSucc) (S.cut z i.succ) i S.ℓ := by
  refine ⟨S.cut_mono .., S.pos.le, ?_, fun j hj => ?_⟩
  · rw [cut_before, cut_after]; unfold ℓ; ring
  · have e : j.castSucc < i.succ ↔ j.castSucc < i.castSucc := by
      change (j:ℕ) < i.val+1 ↔ (j:ℕ) < i.val
      omega
    simp only [cut,e]

def r (i : Fin n) (x : E) (t : ℝ) :=
  (G.W x (S.cut (t-S.offset i) i.succ) - G.W x (S.cut (t-S.offset i) i.castSucc)) / S.ℓ

lemma r_block (i : Fin n) (x z) :
    S.r i x (S.tag z i) = (G.W x (S.cut z i.succ)-G.W x (S.cut z i.castSucc))/S.ℓ := by
  simp [r,tag]

lemma r_bounds (i x t) : S.r i x t ∈ Icc 0 (G.m i) := by
  have b := G.step x (S.step (t-S.offset i) i)
  exact ⟨div_nonneg b.1 S.pos.le, (div_le_iff₀' S.pos).mpr b.2⟩

@[fun_prop]
lemma r_cont {x : X → E} {t : X → ℝ} (hx : Continuous x) (ht : Continuous t) (i) :
    Continuous (fun z => S.r i (x z) (t z)) := by
  have h (j) := G.cert.cont hx (S.cut_cont (ht.sub (continuous_const (y := S.offset i))) j)
    (fun _ => S.cut_mono ..)
  exact ((h _).sub (h _)).div_const _

def rad (x : E) := G.B * ‖x‖^2 + S.s + 2*S.k*n

lemma rad_nonneg (x) : 0 ≤ S.rad x := by
  have := G.hB; have := S.hk; have := S.hs; unfold rad; positivity

@[fun_prop]
lemma rad_cont : Continuous S.rad := by unfold rad; fun_prop

lemma r_high (i x) {t} (ht : S.rad x ≤ t) : S.r i x t = 0 := by
  unfold rad at ht
  have h j l : G.B * ‖x‖^2 ≤ S.cut (t-S.offset i) j l := by
    unfold cut tag
    split_ifs <;> linarith [(S.offset_bounds l).1, (S.offset_bounds i).2, S.hs]
  rw [r,G.high _ _ (h _),G.high _ _ (h _),sub_self,zero_div]

lemma r_low (i x) {t} (ht : t ≤ -(S.rad x)) : S.r i x t = G.m i := by
  unfold rad at ht
  have h j l : S.cut (t-S.offset i) j l ≤ -(G.B * ‖x‖^2) := by
    unfold cut tag
    split_ifs <;> linarith [(S.offset_bounds l).2, (S.offset_bounds i).1, S.hs]
  rw [r,G.low _ _ (h _),G.low _ _ (h _), div_eq_iff S.pos.ne', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
  · rw [(S.step _ i).at_i]; ring
  · intro j _ hj; rw [(S.step _ i).elsewhere _ hj, sub_self]
  · simp

def C (i : Fin n) (x : E) (t : ℝ) := intg t (S.rad x) (S.r i x)

def P (i : Fin n) (x : E) (t : ℝ) :=
  intg (-(S.rad x)) t (fun u => G.m i - S.r i x u)

variable {x : X → E} {t : X → ℝ}

@[fun_prop]
lemma cont_C (i) (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => S.C i (x z) (t z)) := by unfold C; fun_prop

@[fun_prop]
lemma cont_P (i) (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => S.P i (x z) (t z)) := by unfold P; fun_prop

lemma dC (i x t) : HasDerivAt (S.C i x) (-S.r i x t) t :=
  deriv_intg_left _ _ (by fun_prop)

lemma dP (i x t) : HasDerivAt (S.P i x) (G.m i - S.r i x t) t :=
  deriv_intg _ _ (f := fun u => G.m i - S.r i x u) (by fun_prop)

lemma subC (i x a b) : S.C i x a - S.C i x b = intg a b (S.r i x) :=
  sub_eq_iff_eq_add.mpr (intg_chain ..).symm

lemma subP (i x a b) : S.P i x b - S.P i x a = intg a b (fun u => G.m i - S.r i x u) :=
  sub_eq_iff_eq_add'.mpr (intg_chain ..).symm

lemma monoC (i x) : Antitone (S.C i x) := by
  intro a b h
  rw [← sub_nonneg, subC]
  exact intg_nonneg h (by fun_prop) fun _ _ => (S.r_bounds ..).1

lemma monoP (i x) : Monotone (S.P i x) := by
  intro a b h
  rw [← sub_nonneg, subP]
  exact intg_nonneg h (by fun_prop) fun _ _ => sub_nonneg.mpr (S.r_bounds ..).2

lemma high (i x) {t} (ht : S.rad x ≤ t) : S.C i x t = 0 := by
  rw [C,intg_symm,neg_eq_zero, ← (intg (S.rad x) t).zero]
  exact intg_congr ht (by fun_prop) continuous_const fun _ h => S.r_high i x h.1

lemma low (i x) {t} (ht : t ≤ -(S.rad x)) : S.P i x t = 0 := by
  rw [P,intg_symm,neg_eq_zero, ← (intg t (-(S.rad x))).zero]
  exact intg_congr ht (by fun_prop) continuous_const fun _ h =>
    sub_eq_zero.mpr (S.r_low i x h.2).symm

lemma cpos (i x t) : 0 ≤ S.C i x t := by
  rw [← S.high i x (le_max_left _ t)]
  exact S.monoC _ _ (le_max_right ..)

lemma ppos (i x t) : 0 ≤ S.P i x t := by
  rw [← S.low i x (min_le_left _ t)]
  exact S.monoP _ _ (min_le_right ..)

/-- Demand imbalance at center t. -/
def bal (i : Fin n) (x : E) (t : ℝ) := S.C i x t - S.P i x t

lemma bal_eq (i x t) : S.bal i x t = S.bal i x 0 - G.m i*t := by
  have e := S.subP i x 0 t
  rw [Abacus.sub, intg_const, ← S.subC] at e
  unfold bal
  linarith

def right (i : Fin n) (x : E) (t : ℝ) := intg t (S.rad x) (S.C i x)

def left (i : Fin n) (x : E) (t : ℝ) := intg (-(S.rad x)) t (S.P i x)

/-- Half energy about center g; drop inner radius T each way. -/
def cost (i : Fin n) (x : E) (g T : ℝ) := S.right i x (g+T) + S.left i x (g-T)

lemma cost_zero (i x g) : S.cost i x g 0 = S.right i x g + S.left i x g := by simp [cost]

@[fun_prop]
lemma cont_bal (i) (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => S.bal i (x z) (t z)) := by unfold bal; fun_prop

@[fun_prop]
lemma cont_cost (i) {g : X → ℝ} (hx : Continuous x) (hg : Continuous g) (ht : Continuous t) :
    Continuous (fun z => S.cost i (x z) (g z) (t z)) := by
  unfold cost right left; fun_prop

lemma right_eq (i x t b) (h : S.rad x ≤ b) : S.right i x t = intg t b (S.C i x) := by
  have e : intg (S.rad x) b (S.C i x) = 0 := by
    rw [← (intg (S.rad x) b).zero]
    exact intg_congr h (by fun_prop) continuous_const fun _ hu => S.high i x hu.1
  rw [← intg_chain _ (S.rad x), e,add_zero,right]

lemma left_eq (i x t b) (h : b ≤ -(S.rad x)) : S.left i x t = intg b t (S.P i x) := by
  have e : intg b (-(S.rad x)) (S.P i x) = 0 := by
    rw [← (intg b (-(S.rad x))).zero]
    exact intg_congr h (by fun_prop) continuous_const fun _ hu => S.low i x hu.2
  rw [← intg_chain _ (-(S.rad x)), e,zero_add,left]

/-- Any truncation gives a lower bound. -/
lemma trunc (i x g T u v) :
    intg (g+T) u (S.C i x) + intg v (g-T) (S.P i x) ≤ S.cost i x g T := by
  rw [cost, S.right_eq _ _ _ _ (le_max_left _ u), S.left_eq _ _ _ _ (min_le_left _ v),
    ← intg_chain _ u (max _ _), ← intg_chain (min _ _) v]
  refine add_le_add (le_add_of_nonneg_right ?_) (le_add_of_nonneg_left ?_)
  · exact intg_nonneg (le_max_right ..) (by fun_prop) fun _ _ => S.cpos ..
  · exact intg_nonneg (min_le_right ..) (by fun_prop) fun _ _ => S.ppos ..

lemma cost_pos (i x g T) : 0 ≤ S.cost i x g T := by
  simpa only [intg_self,add_zero] using S.trunc i x g T (g+T) (g-T)

lemma right_moment (i x t b) (h : S.rad x ≤ b) :
    intg t b (fun u => (u-t) * S.r i x u) = S.right i x t := by
  have e := intg_parts t b continuous_const (by fun_prop)
    (fun u => (hasDerivAt_id' u).sub_const t) (S.dC i x)
  simpa [S.high i x h, Abacus.neg, S.right_eq i x t b h] using e

lemma left_moment (i x t b) (h : b ≤ -(S.rad x)) :
    intg b t (fun u => (u-t) * (G.m i - S.r i x u)) = -S.left i x t := by
  have e := intg_parts b t continuous_const (by fun_prop)
    (fun u => (hasDerivAt_id' u).sub_const t) (S.dP i x)
  simpa [S.low i x h, S.left_eq i x t b h] using e

lemma telescope (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

lemma block (z : ℝ) (f : Price n → ℝ) :
    ∑ i : Fin n, (f (S.cut z i.succ) - f (S.cut z i.castSucc)) =
      f (S.tag (z-S.s)) - f (S.tag (z+S.s)) := by
  simpa [cut_last,cut_zero] using telescope (fun j => f (S.cut z j))
