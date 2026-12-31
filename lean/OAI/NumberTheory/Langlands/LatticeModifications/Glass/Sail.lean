module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossDeep

/-!
# Two-price tracks and barriers

A curtain is bounded cheaply at the desired fee, and expensively at
a much larger one. Curtains transfer through a box product with
additive extra fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


open scoped Ac
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  {v : Viewport U} {X Y Z : Aerial C}

structure Sail (X : Aerial C) (v : Viewport U) where
  low : ℝ → X.Pic v
  high : ℝ → X.Pic v
  cheap : Track low
  dear : Track high
  ordered (t) : high t ≤ low t

/-- Pay cheaply at fee t, expensively at fee t+M. -/
def curtain (x : Sail X v) (M t : ℝ) := x.low t ⊓ x.high (t+M)

variable (x : Sail X v) {H M N s t u : ℝ}

lemma Sail.film (h : 0 ≤ H) (hs : s ≤ H) : X.Film v H (curtain x M s) :=
  (x.cheap.film h hs).sub inf_le_left

omit [∀ i, LocalCore (C i)] in
lemma Sail.paid (h : 0 ≤ M) : x.high s ≤ curtain x M s :=
  le_inf (x.ordered _) (x.dear.mono (le_add_of_nonneg_right h))

omit [∀ i, LocalCore (C i)] in
lemma Sail.spot {a : X.Pic v} (h : a ≤ curtain x M H) (hs : s ≤ H) :
    lower (H-s) a ≤ curtain x M s := by
  obtain ⟨lo, hi⟩ := le_inf_iff.mp h
  have l := lower_mono (H-s) lo
  have w := lower_mono (H-s) hi
  rw [x.cheap.slide _ (sub_nonneg.mpr hs), sub_sub_cancel] at l
  rw [x.dear.slide _ (sub_nonneg.mpr hs), show H+M-(H-s)=s+M by ring] at w
  exact le_inf l w

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (e : Aerial.Pairing X Y Z)


structure Convoy (x : Sail X v) (y : Sail Y v) (z : Sail Z v) : Prop where
  cheap : z.low = e.duo x.low y.low
  dear : z.high = e.duo x.high y.high

variable {x} {y : Sail Y v} {z : Sail Z v}

lemma Convoy.pay (c : Convoy e x y z) (h : 0 ≤ H)
    (hs : s ≤ H) (ht : t ≤ H) {a b}
    (ha : a ≤ curtain x M s) (hb : b ≤ curtain y N t)
    (price : s+t = u+H) :
    e.cross v H a b ≤ curtain z (M+N) u := by
  have fa := (x.film h hs).sub ha
  have fb := (y.film h ht).sub hb
  obtain ⟨la, ua⟩ := le_inf_iff.mp ha
  obtain ⟨lb, ub⟩ := le_inf_iff.mp hb
  have l := e.paste x.cheap y.cheap h fa fb la lb
  have w := e.paste x.dear y.dear h fa fb ua ub
  rw [price, add_sub_cancel_right, ← c.cheap] at l
  rw [add_add_add_comm, price, show u+H+(M+N)-H=u+(M+N) by ring, ← c.dear] at w
  exact le_inf l w

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
