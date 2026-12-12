module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Envelope
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepChoice
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BandLayout
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Narrow

/-!
# Packed experiment (*Arithmetic estimates* H/K)

Fixed scale. Each block state `x i` has a payout profile
from its Step at full-wire resolution. Here:

* Assemble the main state (`showcase`): tensor, add cold,
  relabel through an **arithmetic-to-Betti** permutation.
* `perform`: shift to floor J, then recenter.
* Matching external reading (`bill`): explicit two-level state
  at floor J.
* K3-profile estimate: their distances to bottom agree up to
  block errors. As in the two applications: either J = 0 or
  there are no extra cold wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena} {ι : Type}

theorem Payout.all [Facts] [Fintype ι] {W : ι → Type} [∀ i, Alphabet (W i)]
    [∀ i, AddCommGroup (W i)]
    {t : Therm} {x : ∀ i, A (W i)} {v ε : ι → ℝ}
    (hx : ∀ i, Payout t (x i) (v i) (ε i)) :
    Payout t (packPi x) (∑ i, v i) (∑ i, ε i) where
  caps := Caps.packPi t.le (fun i => (hx i).caps)
  lower := by
    rw [A.anchor_pi, sq_packPi, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hx i).lower)
  upper := by
    rw [A.anchor_pi, sq_packPi, width_fiber_pi,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hx i).upper)

namespace ArithmeticLayout

open Equiv

variable {I : ι → Type} {K : Region} {X Y C : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
    [Alphabet X] [Alphabet Y] [Alphabet C]
    (e : Rack I K X Y C)
    (G : Glow A)

local notation "Col" i:max => I i × Bool → Word K
local notation "L" => (AllReal I → Word (K.low 0))
local notation "H" => (AllReal I → Word (K.high 0))

section

variable [Finite ι]

def showcase (t : Therm) (σ : Perm X) (x : ∀ i, A (Col i)) : A X :=
  run σ.symm (e.body x (A.anchor C t.l))

def perform (t : Therm) (J : ℝ) (σ : Perm X) (x : ∀ i, A (Col i)) : G X :=
  debut G t J (e.showcase t σ x)

variable [∀ i, Finite (I i)]

def bill (t : Therm) (J : ℝ) : G Y :=
  G.bilevel e.partition J (J + t.width)

variable [Facts] {t : Therm} {σ : Perm X}

omit [Alphabet X] [Alphabet Y] [∀ i, Finite (I i)] in
theorem caps_showcase {x : ∀ i, A (Col i)}
    (hσ : ∀ a b, σ (a+b) = σ a + σ b)
    (hx : ∀ i, Caps t.l t.u (x i)) :
    Caps t.l t.u (e.showcase t σ x) :=
  (e.caps_body hx (caps_anchor A le_rfl t.le)).run (AddEquiv.mk σ hσ).symm

omit [Alphabet Y] [∀ i, Finite (I i)] in
theorem perform_eq {x : ∀ i, A (Col i)} {J : ℝ} (hJ : 0 ≤ J)
    (hσ : ∀ a b, σ (a+b) = σ a + σ b)
    (hx : ∀ i, Caps t.l t.u (x i)) :
    e.perform G t J σ x =
      run σ.symm (debut G t J (e.body x (A.anchor C t.l))) :=
  debut_run G hJ (e.caps_body hx (caps_anchor A le_rfl t.le)) (AddEquiv.mk σ hσ).symm

end

section profile

variable [Fintype ι] [∀ i, Finite (I i)] [Facts] {t : Therm} {σ : Perm X}

omit [Alphabet Y] in
theorem payout_showcase {x : ∀ i, A (Col i)} {ε : ι → ℝ}
    (hσ : ∀ a b, σ (a+b) = σ a + σ b)
    (hx : ∀ i, Payout t (x i) (width (I i × Bool → Word (K.high 0))) (ε i)) :
    Payout t (e.showcase t σ x) (width H) (∑ i, ε i) := by
  have w : width H = ∑ i, width (I i × Bool → Word (K.high 0)) :=
    (width_congr spool.symm.toEquiv).trans (width_fiber_pi _)
  have r := (Payout.all hx).pack (Payout.anchor A t C)
  rw [← w, add_zero, add_zero] at r
  exact (r.thru e.full.symm).thru (AddEquiv.mk σ hσ).symm

theorem profile {x : ∀ i, A (Col i)} {J : ℝ} {ε : ι → ℝ}
    (hJ : 0 ≤ J) (hc : J = 0 ∨ width C = 0)
    (hσ : ∀ a b, σ (a+b) = σ a + σ b)
    (hx : ∀ i, Payout t (x i) (width (I i × Bool → Word (K.high 0))) (ε i)) :
    |dist (e.perform G t J σ x) (G.tile X 0) ^ 2 -
      dist (e.bill G t J) (G.tile Y 0) ^ 2| ≤
      t.width * (2 * J + t.width) * (∑ i, ε i) := by
  have w : J^2 * width L = J^2 * (width X - width H) := by
    rcases hc with h|h
    · rw [h]; ring
    rw [width_congr e.main.toEquiv, width_prod, h, e.width_low_high]
    ring
  rw [bill, bilevel_score G _ hJ (add_nonneg hJ t.width_nonneg) le_rfl,
    sub_zero, sub_zero, w]
  exact (e.payout_showcase hσ hx).debut_zero G hJ

end profile
end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
