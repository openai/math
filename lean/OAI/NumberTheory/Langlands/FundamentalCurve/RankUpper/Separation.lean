module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Separation lemma for filtration moves

A successful list of packets means the packets are the grades of a filtration;
each packet is a formal direct sum of letters. The only closure property always
needed is that two successes combine by interleaving or matching grades (on the
direct sum of two filtered objects).

Suppose all successful lists of singleton packets have nonnegative total cost,
and are collectively exhaustive. Then there is a price function on letters no
greater than cost, such that the total price cannot *decrease* in any refinement
move: replacing a packet by a list of singleton packets. Indeed take the price
minimal subject to nonnegativity. Then one can source any desired input packet,
in lots of many copies, *without* incurring much loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

variable {W : Type*}

/-- Pairwise combination. -/
inductive Interleave : List (List W) → List (List W) → List (List W) → Prop
  | nil : Interleave [] [] []
  | left {x y z p} : Interleave x y z → Interleave (p :: x) y (p :: z)
  | right {x y z p} : Interleave x y z → Interleave x (p :: y) (p :: z)
  | both {x y z p q} : Interleave x y z → Interleave (p :: x) (q :: y) ((p ++ q) :: z)

theorem Interleave.append (x y : List (List W)) : Interleave x y (x ++ y) := by
  induction x with
  | nil =>
    induction y with
    | nil => exact .nil
    | cons _ _ ih => exact .right ih
  | cons _ _ ih => exact .left ih

/-- Abstract setting for separation. -/
structure Market (W : Type*) where
  run : List (List W) → Prop
  nil : run []
  merge {x y z} : run x → run y → Interleave x y z → run z

def singles (x : List W) := x.map (fun a => [a])

def bill (f : W → ℝ) (x : List W) : ℝ := (x.map f).sum

theorem bill_mono {f g : W → ℝ} (h : f ≤ g) (x : List W) : bill f x ≤ bill g x := by
  induction x with
  | nil => exact le_rfl
  | cons _ _ ih => simpa only [bill, List.map_cons, List.sum_cons] using add_le_add (h _) ih

namespace Market

variable (M : Market W)

def Here (a : W) : Prop := ∃ x y, M.run (singles (x ++ a :: y))

/-- A substitution that preserves successful lists. -/
def Move (p x : List W) : Prop :=
  ∀ l r, M.run (l ++ p :: r) → M.run (l ++ singles x ++ r)

def Sound (f : W → ℝ) : Prop :=
  ∀ x, M.run (singles x) → 0 ≤ bill f x


private theorem lower (he : ∀ a, M.Here a) (s : Set (W → ℝ)) (hs : ∀ f ∈ s, M.Sound f)
    (dir : DirectedOn (· ≥ ·) s) (hne : s.Nonempty) :
    ∃ f, M.Sound f ∧ ∀ g ∈ s, f ≤ g := by
  let S (a : W) := (fun f : W → ℝ => f a) '' s
  let f (a : W) := sInf (S a)
  obtain ⟨c, hc⟩ := hne
  have bd (a : W) : BddBelow (S a) := by
    obtain ⟨x, y, hr⟩ := he a
    refine ⟨- bill c x - bill c y, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, hk, h₁, h₂⟩ := dir g hg c hc
    change _ ≤ g a
    have h : 0 ≤ bill k x + (k a + bill k y) := by simpa [bill] using hs k hk _ hr
    linarith [h₁ a, bill_mono h₂ x, bill_mono h₂ y]
  have approx (x : List W) : ∀ t, bill f x < t → ∃ g ∈ s, bill g x < t := by
    induction x with
    | nil => exact fun _ h => ⟨c, hc, h⟩
    | cons a x ih =>
      intro t h
      have h' : sInf (S a) < t - bill f x := by
        apply lt_sub_iff_add_lt.mpr
        simpa [bill] using h
      obtain ⟨_, ⟨g, hg, rfl⟩, ht⟩ :=
        exists_lt_of_csInf_lt (show (S a).Nonempty from ⟨_, c, hc, rfl⟩) h'
      obtain ⟨p, hp, hp'⟩ := ih (t - g a) (by linarith)
      obtain ⟨k, hk, h₁, h₂⟩ := dir g hg p hp
      have h : k a + bill k x < t := by linarith [h₁ a, bill_mono h₂ x]
      exact ⟨k, hk, by simpa [bill]⟩
  refine ⟨f, ?_, fun g hg a => csInf_le (bd a) ⟨g, hg, rfl⟩⟩
  intro x hx
  by_contra! ht
  obtain ⟨g, hg, h⟩ := approx _ _ ht
  exact h.not_ge (hs g hg x hx)

private theorem minimal (he : ∀ a, M.Here a) {c : W → ℝ} (hc : M.Sound c) :
    ∃ f, f ≤ c ∧ Minimal M.Sound f :=
  zorn_le_nonempty₀ (α := (W → ℝ)ᵒᵈ) {f | M.Sound f}
    (fun s hs hdir x hx => M.lower he s (fun _ h => hs h) hdir.directedOn ⟨x, hx⟩)
    c hc

@[simp] private theorem bill_append (f : W → ℝ) (x y : List W) :
    bill f (x ++ y) = bill f x + bill f y := by simp [bill]

@[simp] private theorem singles_append (x y : List W) :
    singles (x ++ y) = singles x ++ singles y := by simp [singles]

/-- A list of packets consisting of n selected packets p and leftover singles costing a. -/
private inductive Lot (f : W → ℝ) (p : List W) : ℕ → ℝ → List (List W) → Prop
  | stop (x) : Lot f p 0 (bill f x) (singles x)
  | step {n a l} (x) : Lot f p n a l →
      Lot f p (n+1) (bill f x + a) (singles x ++ p :: l)

variable {M} {f : W → ℝ} {p q : List W} {a b : ℝ} {n m : ℕ} {l k : List (List W)}

private theorem Lot.prepend (x) (h : Lot f p n a l) :
    Lot f p n (bill f x + a) (singles x ++ l) := by
  cases h with
  | stop y => simpa using (Lot.stop (f := f) (p := p) (x ++ y))
  | step y hy => simpa [add_assoc] using Lot.step (x ++ y) hy

private theorem Lot.append (h : Lot f p n a l) (g : Lot f p m b k) :
    Lot f p (n+m) (a+b) (l ++ k) := by
  induction h with
  | stop x => simpa using g.prepend x
  | step x _ ih => simpa [Nat.succ_add, add_assoc] using Lot.step x ih

theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Interleave.prepend
    {z} (h : Interleave l k z) (x y : List (List W)) :
    Interleave (x ++ l) (y ++ k) ((x ++ y) ++ z) := by
  induction x with
  | nil =>
    induction y with
    | nil => exact h
    | cons _ _ ih => exact .right ih
  | cons _ _ ih => exact .left ih

private theorem Lot.merge (h : Lot f p n a l) (g : Lot f q n b k) :
    ∃ z, Interleave l k z ∧ Lot f (p ++ q) n (a+b) z := by
  induction h generalizing b k with
  | stop x =>
    obtain ⟨y⟩ := g
    exact ⟨_, .append _ _, by simpa using Lot.stop (f := f) (p := p++q) (x ++ y)⟩
  | step x _ ih =>
    cases g with
    | step y hy =>
      obtain ⟨z, hz, hz'⟩ := ih hy
      refine ⟨_, hz.both.prepend _ _, ?_⟩
      rw [add_add_add_comm]
      simpa using Lot.step (x ++ y) hz'

private theorem Lot.test (h : Lot f p n a l) (pq : M.Move p q) (hf : M.Sound f)
    (x : List W) (hx : M.run (singles x ++ l)) :
    0 ≤ bill f x + a + n * bill f q := by
  induction h generalizing x with
  | stop y => simpa using hf (x ++ y) (by simpa using hx)
  | step y _ ih =>
    have h := pq (singles x ++ singles y) _ (by simpa using hx)
    have h' := ih (x ++ y ++ q) (by simpa using h)
    simp only [bill_append] at h'
    push_cast
    linarith

variable (M) (f)

/-- Existence of a successful lot. -/
private def Has (p : List W) (n : ℕ) (a : ℝ) : Prop :=
  ∃ l, M.run l ∧ Lot f p n a l

private def Cheap (p : List W) : Prop :=
  ∀ ε > (0:ℝ), ∃ n : ℕ, 0 < n ∧ ∃ a, M.Has f p n a ∧ a + n * bill f p < n * ε

variable {M f}

private theorem Has.mult (h : M.Has f p n a) (m : ℕ) :
    M.Has f p (m * n) (m * a) := by
  induction m with
  | zero =>
    simp only [zero_mul, Nat.cast_zero]
    exact ⟨[], M.nil, Lot.stop []⟩
  | succ m ih =>
    obtain ⟨_, h₁, h₂⟩ := h
    obtain ⟨_, g₁, g₂⟩ := ih
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact ⟨_, M.merge g₁ h₁ (.append _ _), g₂.append h₂⟩

private theorem Cheap.append (hp : M.Cheap f p) (hq : M.Cheap f q) : M.Cheap f (p ++ q) := by
  intro ε hε
  obtain ⟨n, hn, a, ha, h⟩ := hp _ (half_pos hε)
  obtain ⟨m, hm, b, hb, g⟩ := hq _ (half_pos hε)
  obtain ⟨_, h₁, h₂⟩ := ha.mult m
  obtain ⟨_, g₁, g₂⟩ := hb.mult n
  rw [Nat.mul_comm] at g₂
  obtain ⟨z, hz, hz'⟩ := h₂.merge g₂
  refine ⟨m*n, Nat.mul_pos hm hn, _, ⟨z, M.merge h₁ g₁ hz, hz'⟩, ?_⟩
  rw [bill_append, Nat.cast_mul]
  linarith [mul_lt_mul_of_pos_left h (show (0:ℝ) < m by exact_mod_cast hm),
    mul_lt_mul_of_pos_left g (show (0:ℝ) < n by exact_mod_cast hn)]

private theorem cheap_one (hf : Minimal M.Sound f) (w : W) : M.Cheap f [w] := by
  classical
  intro ε hε
  let g x := if x = w then f w - ε else f x
  have h : g ≤ f := by
    intro x
    by_cases hx : x = w <;> simp [g,hx,hε.le]
  have bad : ¬ M.Sound g := fun hg => by
    have := hf.2 hg h w
    simp [g,hε.not_ge] at this
  simp only [Sound, not_forall, not_le] at bad
  obtain ⟨x, hx, hx'⟩ := bad
  have aux (x : List W) : ∃ n a, Lot f [w] n a (singles x) ∧
      bill g x = a + n * (f w - ε) := by
    induction x with
    | nil => exact ⟨_, _, Lot.stop [], by simp [bill]⟩
    | cons y x ih =>
      obtain ⟨n, a, ha, hb⟩ := ih
      rw [show bill g (y :: x) = g y + bill g x by simp [bill], hb]
      by_cases h : y = w
      · subst y
        exact ⟨n+1, _, Lot.step [] ha, by simp [g,bill]; ring⟩
      · exact ⟨n, _, ha.prepend [y], by simp [g,bill,h,add_assoc]⟩
  obtain ⟨n, a, ha, hb⟩ := aux x
  have hn : 0 < n := by
    have h := ha.test (M := M) (q := [w])
      (fun _ _ h => by simpa [singles] using h) hf.1 [] hx
    by_contra! h'
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h'
    simp [bill] at h
    exact hx'.not_ge (by simpa [hb])
  refine ⟨n, hn, a, ⟨_, hx, ha⟩, ?_⟩
  rw [show bill f [w] = f w by simp [bill]]
  linarith

theorem separate (M : Market W) (he : ∀ a, M.Here a) {c : W → ℝ} (hc : M.Sound c) :
    ∃ f, f ≤ c ∧ M.Sound f ∧
      ∀ p q, p ≠ [] → M.Move p q → bill f p ≤ bill f q := by
  obtain ⟨f, h, hf⟩ := M.minimal he hc
  have cheap (p : List W) (hp : p ≠ []) : M.Cheap f p := by
    induction p with
    | nil => contradiction
    | cons w p ih =>
      by_cases h : p = []
      · subst p; exact cheap_one hf w
      · exact (cheap_one hf w).append (ih h)
  refine ⟨f, h, hf.1, ?_⟩
  intro p q hp hm
  by_contra! h
  obtain ⟨n, _, a, ⟨l, hl, hl'⟩, ha⟩ := cheap p hp _ (sub_pos.mpr h)
  have hx := hl'.test hm hf.1 [] hl
  rw [show bill f [] = 0 from rfl] at hx
  linarith

end Market

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
