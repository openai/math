module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.EllipticRank.Oracle.Ops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

attribute [rich_pred] Reward Global TwoWay Penalty
attribute [rich_legal] Global.legal Reward.legal
attribute [rich_pull] Global.pull Reward.pull

variable {G : Scale} {I J : Obj} {f g : I → G.R}

@[rich_pull] theorem Penalty.pull (h : Penalty f) (u : J → I)
    (hu : IsInternal u := by rich) :
    Penalty (fun j => f (u j)) :=
  Reward.pull h u hu

@[rich_pull] theorem TwoWay.pull (h : TwoWay f) (u : J → I)
    (hu : IsInternal u := by rich) :
    TwoWay (fun j => f (u j)) :=
  ⟨h.1.pull u hu,h.2.pull u hu⟩

@[rich_legal] theorem Penalty.legal (h : Penalty f) : Legal f := by
  let m := fun i => -f i
  have : Legal m := Reward.legal h
  have : Legal (fun i => - m i) := by legal
  simpa only [m,neg_neg] using this

@[rich_legal] theorem TwoWay.legal (h : TwoWay f) : Legal f :=
  h.1.legal

theorem Penalty.congr (h : Penalty f) (e : ∀ i, f i = g i) : Penalty g :=
  funext e ▸ h

theorem TwoWay.congr (h : TwoWay f) (e : ∀ i, f i = g i) : TwoWay g :=
  funext e ▸ h

@[rich 720] theorem TwoWay.reward (h : TwoWay f) : Reward f := h.1

@[rich 720] theorem TwoWay.penalty (h : TwoWay f) : Penalty f := h.2

theorem Global.penalty (h : Global f) : Penalty f := h.neg.reward

@[rich 200] theorem Global.twoWay (h : Global f) : TwoWay f := ⟨h.reward,h.penalty⟩

@[rich 210] theorem TwoWay.mk (h : Reward f) (k : Penalty f) : TwoWay f := ⟨h,k⟩

/-- Petit implies global by factoring along a small projection. -/
@[rich 200] theorem Petit.global (h : Petit f) : Global f := by
  obtain ⟨_,r,x,l,rfl⟩ := h.factor
  exact l.global.pull r

attribute [rich high] Global.const

@[rich high] theorem TwoWay.const (x : G.R) : TwoWay (fun _ : I => x) :=
  (Global.const _).twoWay

attribute [rich] Global.add Global.sub Global.max Global.min Global.mul
  Global.neg Global.abs Global.pow Global.sqrt Global.inv Global.div Global.res
attribute [rich 1010] Global.div_const
attribute [rich] Reward.add Reward.max

@[rich] theorem Reward.penalty_neg (h : Reward f) : Penalty (fun i => -f i) := by
  simpa only [Penalty,neg_neg]

@[rich] theorem Penalty.reward_neg (h : Penalty f) : Reward (fun i => -f i) := h

@[rich] theorem TwoWay.neg (h : TwoWay f) : TwoWay (fun i => -f i) :=
  ⟨h.2.reward_neg,h.1.penalty_neg⟩

@[rich] theorem Penalty.add (h : Penalty f) (k : Penalty g) : Penalty (fun i => f i + g i) := by
  simp only [Penalty,neg_add]
  exact Reward.add h k

@[rich] theorem TwoWay.add (h : TwoWay f) (k : TwoWay g) : TwoWay (fun i => f i + g i) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

@[rich] theorem Reward.sub_penalty (h : Reward f) (k : Penalty g) :
    Reward (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.reward_neg

@[rich] theorem Penalty.sub_reward (h : Penalty f) (k : Reward g) :
    Penalty (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.penalty_neg

@[rich] theorem TwoWay.sub (h : TwoWay f) (k : TwoWay g) : TwoWay (fun i => f i - g i) :=
  ⟨h.1.sub_penalty k.2,h.2.sub_reward k.1⟩

@[rich] theorem Penalty.min (h : Penalty f) (k : Penalty g) :
    Penalty (fun i => min (f i) (g i)) := by
  simpa only [Penalty, neg_inf] using Reward.max h k

@[rich] theorem TwoWay.reward_abs (h : TwoWay f) : Reward (fun i => |f i|) :=
  h.1.max h.2.reward_neg

theorem Penalty.mul_left (h : Penalty f) (k : Global g) (nn : ∀ i, 0 ≤ g i) :
    Penalty (fun i => g i * f i) := by
  simpa only [Penalty,mul_neg] using h.reward_neg.mul_left k nn

theorem Penalty.mul_right (h : Penalty f) (k : Global g) (nn : ∀ i, 0 ≤ g i) :
    Penalty (fun i => f i * g i) :=
  (h.mul_left k nn).congr fun _ => mul_comm ..

/-- Multiply by a global: write it as a difference of two
nonnegative globals. -/
theorem TwoWay.mul_left (h : TwoWay f) (k : Global g) : TwoWay (fun i => g i * f i) := by
  let a i := max (g i) 0
  have ha : Global a := k.max (.const _)
  have n : ∀ i, 0 ≤ a i := fun _ => le_max_right ..
  have m : ∀ i, 0 ≤ a i - g i := fun _ => sub_nonneg.mpr (le_max_left ..)
  have b : TwoWay (fun i => a i * f i) :=
    ⟨h.1.mul_left ha n,h.2.mul_left ha n⟩
  have c : TwoWay (fun i => (a i - g i)* f i) :=
    ⟨h.1.mul_left (ha.sub k) m,h.2.mul_left (ha.sub k) m⟩
  exact (b.sub c).congr fun i => by rw [← sub_mul, sub_sub_cancel]

theorem TwoWay.mul_right (h : TwoWay f) (k : Global g) : TwoWay (fun i => f i * g i) :=
  (h.mul_left k).congr fun _ => mul_comm ..

/-! Prefer multiplication by a coefficient on the left; check sign
conditions first where present. -/

namespace RichRules

@[rich 1001] theorem mul_reward_left (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Reward f) : Reward (fun i => g i * f i) :=
  h.mul_left k n

@[rich 1000] theorem mul_reward_right (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Reward f) : Reward (fun i => f i * g i) :=
  h.mul_right k n

@[rich] theorem div_reward (n : ∀ i, 0 ≤ g i)
    (k : Global (fun i => (g i)⁻¹))
    (h : Reward f) : Reward (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i => inv_nonneg.mpr (n i))

@[rich 1001] theorem mul_penalty_left (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Penalty f) : Penalty (fun i => g i * f i) :=
  h.mul_left k n

@[rich 1000] theorem mul_penalty_right (n : ∀ i, 0 ≤ g i) (k : Global g)
    (h : Penalty f) : Penalty (fun i => f i * g i) :=
  h.mul_right k n

@[rich] theorem div_penalty (n : ∀ i, 0 ≤ g i)
    (k : Global (fun i => (g i)⁻¹))
    (h : Penalty f) : Penalty (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k (fun i => inv_nonneg.mpr (n i))

@[rich 1001] theorem mul_twoway_left (k : Global g)
    (h : TwoWay f) : TwoWay (fun i => g i * f i) :=
  h.mul_left k

@[rich 1000] theorem mul_twoway_right (k : Global g)
    (h : TwoWay f) : TwoWay (fun i => f i * g i) :=
  h.mul_right k

@[rich] theorem div_twoway (k : Global (fun i => (g i)⁻¹))
    (h : TwoWay f) : TwoWay (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using h.mul_right k

@[rich 999] theorem mul_reward_left_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Penalty f) : Reward (fun i => g i * f i) := by
  simpa only [neg_mul_neg] using h.reward_neg.mul_left k.neg (fun i => neg_nonneg.mpr (n i))

@[rich 998] theorem mul_reward_right_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Penalty f) : Reward (fun i => f i * g i) := by
  simpa only [neg_mul_neg] using h.reward_neg.mul_right k.neg (fun i => neg_nonneg.mpr (n i))

@[rich 999] theorem mul_penalty_left_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Reward f) : Penalty (fun i => g i * f i) := by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_left k.neg (fun i => neg_nonneg.mpr (n i))

@[rich 998] theorem mul_penalty_right_nonpos (n : ∀ i, g i ≤ 0) (k : Global g)
    (h : Reward f) : Penalty (fun i => f i * g i) := by
  simpa only [neg_mul_neg] using h.penalty_neg.mul_right k.neg (fun i => neg_nonneg.mpr (n i))

@[rich 998] theorem div_reward_nonpos (n : ∀ i, g i ≤ 0)
    (k : Global (fun i => (g i)⁻¹))
    (h : Penalty f) : Reward (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul_reward_right_nonpos (fun i => inv_nonpos.mpr (n i)) k h

@[rich 998] theorem div_penalty_nonpos (n : ∀ i, g i ≤ 0)
    (k : Global (fun i => (g i)⁻¹))
    (h : Reward f) : Penalty (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul_penalty_right_nonpos (fun i => inv_nonpos.mpr (n i)) k h
