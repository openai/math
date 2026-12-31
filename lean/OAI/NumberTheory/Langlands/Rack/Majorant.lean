module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Zorn

/-!
# Maximal prices

A separation theorem for an abelian semigroup. We construct
an additive majorant of a nonnegative superadditive function `F`,
subject to vanishing on a prescribed subsemigroup.
The extra content beyond bare separation is automatically enforced
Lipschitz bounds and preservation of superadditivity along
any larger ternary relation (modeling extension data).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Rack

variable {S : Type*} [AddCommSemigroup S]

@[expose] public section

/-- One-sided bound comparing two states in presence of arbitrary spectator. -/
def Cost (F : S → ℝ) (x y : S) (t : ℝ) : Prop :=
  ∀ z, F (x + z) ≤ t + F (y + z)

/-- Superadditivity along extensions, including ordinary superadditivity. -/
def Above (R : S → S → S → Prop) (p : S → ℝ) : Prop :=
  ∀ ⦃x y z⦄, R x y z → p x + p y ≤ p z

structure Market (F : S → ℝ) (P : S → Prop) (R : S → S → S → Prop) : Prop where
  split (x y) : R x y (x + y)
  sum {x y z u v w} : R x y z → R u v w → R (x + u) (y + v) (z + w)
  nonneg (x) : 0 ≤ F x
  above : Above R F
  free {x} : P x → F x ≤ 0
  closed {x y} : P x → P y → P (x + y)
  cover (x) : ∃ y t, P y ∧ Cost F x y t

structure Pricing (F : S → ℝ) (P : S → Prop) (R : S → S → S → Prop)
    (p : S → ℝ) : Prop where
  bounds (x) : F x ≤ p x
  free {x} : P x → p x = 0
  add (x y) : p (x + y) = p x + p y
  above : Above R p
  cost {x y t} : Cost F x y t → p x - p y ≤ t

end

namespace Market

variable {F : S → ℝ} {P : S → Prop} {R : S → S → S → Prop}
variable (M : Market F P R)

private structure Book (F : S → ℝ) (Q : S → ℝ → Prop) : Prop where
  add {x y a b} : Q x a → Q y b → Q (x + y) (a + b)
  bounds {x a} : Q x a → F x ≤ a

private structure Full (F : S → ℝ) (P : S → Prop) (R : S → S → S → Prop)
    (Q : S → ℝ → Prop) : Prop extends Market F P R, Book F Q where
  maximal : Maximal (Book F) Q
  zero {x : S} : P x → Q x 0

include M in
private lemma exists_full : ∃ Q, Full F P R Q := by
  have init : Book F (fun x a ↦ P x ∧ a = 0) :=
    ⟨by rintro x y a b ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨M.closed hx hy, zero_add _⟩,
     by rintro x a ⟨hx,rfl⟩; exact M.free hx⟩
  refine Exists.elim (zorn_le_nonempty₀ {Q | Book F Q} ?_ _ init)
    (fun Q ⟨h,m⟩ ↦ ⟨Q, M, m.1, m, fun hx ↦ h _ _ ⟨hx,rfl⟩⟩)
  intro C sub chain _ _
  have g : ∀ Q ∈ C, Book F Q := fun _ hQ ↦ sub hQ
  refine ⟨fun x a ↦ ∃ Q ∈ C, Q x a, ⟨?_,?_⟩, fun Q hQ x a h ↦ ⟨Q,hQ,h⟩⟩
  · rintro x y a b ⟨U,u,hx⟩ ⟨V,v,hy⟩
    obtain ⟨W,w,f,t⟩ := chain.directedOn U u V v
    exact ⟨W,w,(g W w).add (f _ _ hx) (t _ _ hy)⟩
  · rintro x a ⟨U,u,hx⟩
    exact (g U u).bounds hx

-- Iteration with no empty element.
private def pad (x : S) : ℕ → S → S
  | 0, z => z
  | n+1, z => x + pad x n z

private lemma pad_left (x) (n) (z w : S) :
    pad x n z + w = pad x n (z + w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad, add_assoc, ih]; rfl

private lemma pad_right (x) (n) (z w : S) :
    z + pad x n w = pad x n (z + w) := by
  rw [add_comm, pad_left, add_comm]

private lemma pad_pad (x) (m n) (z : S) :
    pad x m (pad x n z) = pad x (m+n) z := by
  induction m with
  | zero => rw [pad, zero_add]
  | succ m ih => rw [pad, ih, Nat.succ_add]; rfl

namespace Full

variable {x y z : S} {a b t : ℝ} {Q : S → ℝ → Prop} (A : Full F P R Q)
include A

private lemma test (hx : Q x a) (n : ℕ) (hy : Q y b) :
    F (pad x n y) ≤ n * a + b := by
  apply A.bounds
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_add]; exact hy
  | succ n ih =>
    rw [pad]
    convert A.add hx ih using 1
    rw [Nat.cast_succ]
    ring

-- Conversely, if the proposed quote covers all floors after adding
-- copies with an arbitrary quoted spectator, then it is valid.
private lemma accept (h : ∀ n : ℕ, ∀ z t, Q z t → F (pad x n z) ≤ n * a + t) : Q x a := by
  let Q' (y : S) (b : ℝ) : Prop := ∀ z t, Q z t →
    ∃ n : ℕ, ∃ w s, Q w s ∧ y + z = pad x n w ∧ b + t = n * a + s
  have sub : Q ≤ Q' := fun y b hy z t hz ↦
    ⟨0, _, _, A.add hy hz, rfl, by rw [Nat.cast_zero, zero_mul, zero_add]⟩
  have added : Q' x a := fun z t hz ↦
    ⟨1, z, t, hz, rfl, by rw [Nat.cast_one, one_mul]⟩
  refine A.maximal.2 (show Book F Q' from ⟨?_,?_⟩) sub x a added
  · intro u v b c hu hv z t hz
    obtain ⟨n,w,s,hw,ew,rw⟩ := hv z t hz
    obtain ⟨m,y,d,hy,ey,ry⟩ := hu w s hw
    exact ⟨n+m,y,d,hy, by rw [add_assoc, ew, pad_right, ey, pad_pad],
      by rw [Nat.cast_add]; linarith⟩
  · intro y b hy
    obtain ⟨z,_,pz,_⟩ := A.cover x
    obtain ⟨n,w,s,hw,ew,rw⟩ := hy z 0 (A.zero pz)
    have r := A.above (A.split y z)
    rw [ew] at r
    linarith [A.nonneg z, h n w s hw]

private lemma move (c : Cost F x y t) (hy : Q y b) : Q x (t+b) := by
  have cost (n : ℕ) (z : S) : F (pad x n z) ≤ n * t + F (pad y n z) := by
    induction n generalizing z with
    | zero => simp [pad]
    | succ n ih =>
      rw [pad, pad, Nat.cast_succ]
      have r := ih (y + z)
      rw [← pad_right, ← pad_right] at r
      linarith [c (pad x n z)]
  refine A.accept (fun n z s hz ↦ ?_)
  linear_combination cost n z + A.test hy n hz

private def price (Q : S → ℝ → Prop) (x : S) := sInf {a | Q x a}

private lemma le_price (h : ∀ b, Q x b → a ≤ b) : a ≤ price Q x := by
  obtain ⟨y,t,py,c⟩ := A.cover x
  exact le_csInf ⟨_,A.move c (A.zero py)⟩ h

private lemma price_le (hx : Q x a) : price Q x ≤ a :=
  csInf_le (s := {b | Q x b}) ⟨_,fun _ ↦ A.bounds⟩ hx

private lemma priced (x) : Q x (price Q x) := by
  refine A.accept (fun n z s hz ↦ ?_)
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul, zero_add]; exact A.bounds hz
  have hn : 0 < (n.succ:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hn]
  refine A.le_price fun b hb ↦ ?_
  rw [div_le_iff₀' hn, sub_le_iff_le_add]
  exact A.test hb _ hz

private def Win (F : S → ℝ) (Q : S → ℝ → Prop) (x : S) (a : ℝ) (n : ℕ) : Prop :=
  ∃ z s, Q z s ∧ n * a + s < F (pad x n z)

private lemma win (h : a < price Q x) : ∃ n > 0, Win F Q x a n := by
  by_contra! k
  refine h.not_ge (A.price_le (A.accept (fun n z s hz ↦ ?_)))
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul, zero_add]; exact A.bounds hz
  exact le_of_not_gt (fun hh ↦ k _ (Nat.succ_pos n) ⟨_,_,hz,hh⟩)

private lemma repeat_win {n m : ℕ} (h : Win F Q x a n) (hm : 0 < m) : Win F Q x a (m*n) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Nat.succ_eq_add_one, zero_add, one_mul]; exact h
  | succ m _ ih =>
    obtain ⟨u,b,hu,gu⟩ := ih
    obtain ⟨v,c,hv,gv⟩ := h
    refine ⟨_,_,A.add hu hv,?_⟩
    have g := A.above (A.split (pad x (m*n) u) (pad x n v))
    rw [pad_left, pad_right, pad_pad] at g
    rw [Nat.succ_mul, Nat.cast_add]
    linear_combination gu + gv + g

-- Key property: to compare the prices along a ternary extension,
-- bring witnesses to a common multiplicity by adding copies, then
-- superadditivity of F along the repeated extension controls their sum.
private lemma key (r : R x y z) (hx : a < price Q x) (hy : b < price Q y) :
    a + b < price Q z := by
  obtain ⟨n,hn,h⟩ := A.win hx
  obtain ⟨m,hm,k⟩ := A.win hy
  have hh := A.repeat_win h hm
  rw [Nat.mul_comm] at hh
  obtain ⟨u,c,hu,gu⟩ := hh
  obtain ⟨v,d,hv,gv⟩ := A.repeat_win k hn
  have ext (i) : R (pad x i u) (pad y i v) (pad z i (u + v)) := by
    induction i with
    | zero => exact A.split u v
    | succ i ih => exact A.sum r ih
  refine lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg (n*m))
  linear_combination gu + gv + A.above (ext (n*m)) + A.test (A.priced z) (n*m) (A.add hu hv)

private lemma price_above : Above R (price Q) := by
  intro x y z r
  by_contra! k
  let d := (price Q x + price Q y - price Q z) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr k)
  have := A.key r (sub_lt_self _ hd) (sub_lt_self _ hd)
  dsimp [d] at this
  linarith

end Full

include M in
public theorem pricing : ∃ p, Pricing F P R p := by
  obtain ⟨Q,A⟩ := M.exists_full
  exact ⟨_, {
    bounds x := A.bounds (A.priced x)
    free hx := le_antisymm (A.price_le (A.zero hx))
      ((M.nonneg _).trans (A.bounds (A.priced _)))
    add x y := le_antisymm (A.price_le (A.add (A.priced x) (A.priced y))) (A.price_above (M.split x y))
    above := A.price_above
    cost h := sub_le_iff_le_add.mpr (A.price_le (A.move h (A.priced _))) }⟩

end Market
end OAI.NumberTheory.Langlands.Rack
