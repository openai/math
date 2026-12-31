module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PaintWidth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
import Mathlib.Topology.Semicontinuity.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted fee caps: degree exchange
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- Cost plus shift per unit rank, covered by c. -/
def Covers (A : R.Bundle) (s : ℝ) (x : A.Cut) (c : ℝ) : Prop :=
  - A.d x ≤ ↑(c - s * rk x)

/-- Degree upper bound per unit rank. -/
def Capped (A : R.Bundle) (s : ℝ) : Prop :=
  ∀ x, A.d x ≤ ↑(s * rk x)

namespace Covers

variable {A B : R.Bundle} {s t c d : ℝ} {x : A.Cut} {y : B.Cut} {z : A.Cut}

lemma bot : Covers A s ⊥ 0 := by
  have e : rk (⊥ : A.Cut) = 0 := (len _).sb_bot _
  simp [Covers, Bundle.d_bot, e]

lemma top (h : -A.deg + s * A.rank ≤ c) : Covers A s ⊤ c := by
  have e : rk (⊤ : A.Cut) = A.rank := (len _).sb_top _
  rw [Covers, EReal.neg_le, ← EReal.coe_neg,e]
  apply le_trans _ A.deg_le_d_top
  rw [EReal.coe_le_coe_iff]
  linarith

lemma clear (h : A.Clear x) : Covers A 0 x 0 := by unfold Bundle.Clear at h; simp [Covers, h]

lemma mono (h : Covers A s x c) (le : c ≤ d) : Covers A s x d :=
  h.trans (EReal.coe_le_coe (by gcongr))

lemma shift (h : Covers A s x c) (le : c + (t-s) * rk x ≤ d) : Covers A t x d :=
  h.trans (EReal.coe_le_coe (by linarith))

lemma lower : Covers A s x c ↔ ↑(s * rk x - c) ≤ A.d x := by
  rw [Covers, EReal.neg_le, ← EReal.coe_neg, neg_sub]

lemma nonneg (h : Covers A s x c) (a : Capped A s) : 0 ≤ c := by
  have le := EReal.coe_le_coe_iff.mp ((lower.mp h).trans (a _))
  linarith

lemma is_clear (h : Covers A 0 x 0) (a : A.Neutral) : A.Clear x :=
  (a.nonpos _).antisymm (by simpa using lower.mp h)

def Pair (A B : R.Bundle) (s : ℝ) (x : A.Cut) (y : B.Cut) (c : ℝ) : Prop :=
  ↑(s * (rk x + rk y) - c) ≤ A.d x + B.d y

lemma pair (hx : Covers A s x c) (hy : Covers B s y d) : Pair A B s x y (c+d) := by
  apply le_trans _ (add_le_add (lower.mp hx) (lower.mp hy))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

lemma Pair.symm (h : Pair A B s x y c) : Pair B A s y x c := by
  rw [Pair, add_comm (B.d y), add_comm (rk y)]
  exact h

lemma Pair.left (h : Pair A B s x y c) (b : Capped B s) : Covers A s x c := by
  apply lower.mpr
  apply (EReal.addLECancellable_coe (s * rk y)).add_le_add_iff_right.mp
  rw [← EReal.coe_add, show s * rk x - c + s * rk y = s * (rk x + rk y)-c by ring]
  exact h.trans (add_le_add le_rfl (b y))

lemma Pair.right (h : Pair A B s x y c) (a : Capped A s) : Covers B s y c := h.symm.left a

variable {f : Mor A.gen B.gen}

lemma Pair.exchange (h : Pair A B s x y c) (hf : A.Integral B f) :
    Pair B A s (f.push x ⊔ y) (x ⊓ f.pull y) c := by
  have e : rk (f.push x ⊔ y) + rk (x ⊓ f.pull y) = rk x + rk y :=
    R.rank_exchange f x y
  rw [Pair, e]
  exact h.trans (hf.exchange _ _)

lemma push (hx : Covers A s x c) (hf : A.Integral B f) (a : Capped A s) :
    Covers B s (f.push x) c := by
  simpa using ((hx.pair bot).exchange hf).left a

lemma pull (hx : Covers A s ⊤ c) (hy : Covers B s y d)
    (hf : A.Integral B f) (b : Capped B s) : Covers A s (f.pull y) (c+d) := by
  simpa using ((hx.pair hy).exchange hf).right b

lemma inf (hx : Covers A s x c) (hz : Covers A s z d) (a : Capped A s) :
    Covers A s (x ⊓ z) (c+d) := by
  simpa using ((hx.pair hz).exchange A.integral_aid).right a

lemma sup (hx : Covers A s x c) (hz : Covers A s z d) (a : Capped A s) :
    Covers A s (x ⊔ z) (c+d) := by
  simpa using ((hx.pair hz).exchange A.integral_aid).left a

end Covers

namespace Capped

variable {A : R.Bundle} {s t : ℝ}

lemma mono (a : Capped A s) (le : s ≤ t) : Capped A t := by
  intro x
  exact (a x).trans (EReal.coe_le_coe <| mul_le_mul_of_nonneg_right le ((len _).sb_nonneg x))

lemma neutral (a : A.Neutral) : Capped A 0 := by
  intro x
  simpa using a.nonpos x

lemma closed_clear [Coherent R] (a : A.Neutral) : IsClosed {x | A.Clear x} := by
  have e : {x | A.Clear x} = {x | 0 ≤ A.d x} := by
    ext x
    exact ⟨fun h => le_of_eq (Eq.symm h), (a.nonpos x).antisymm⟩
  rw [e]
  exact (Coherent.usc A).isClosed_preimage _

end Capped

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Shifted fee caps on slots; cost of backed glyphs
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L} {t : Terrain}

namespace Glyph

lemma shift_pos (X : Box L) : 0 < shift X :=
  mul_pos (mul_pos (by norm_num) X.pos) X.band.lower_pos

lemma budget_mono {r c d : ℝ} (hr : 0 ≤ r) (cd : c ≤ d) (X : Box L) :
    budget X r c ≤ budget X r d := by
  have := X.band.lower_pos
  unfold budget
  gcongr

lemma budget_add (X : Box L) (r c d) :
    budget X r (c+d) = budget X r c + budget X r d := by unfold budget; ring

lemma budget_scale (X : Box L) {r : ℝ} (h : r ≠ 0) (r' c) :
    budget X r (c * r' / r) = budget X r' c := by
  unfold budget
  rw [div_mul_cancel₀ _ h]

/-- Slot width fraction v (width per unit age), len ℓ. -/
def tariff (c v ℓ : ℝ) : ℝ :=
  (Real.exp ℓ - 1) * (v + c * Real.log (2/ℓ)) + 10 * ℓ

def htariff (c ℓ : ℝ) : ℝ :=
  tariff c ℓ ℓ + 10 * ℓ

end Glyph

open Glyph

lemma upper_eq (I : FBand L) : I.upper = Real.exp I.len * I.lower := by
  unfold FBand.len FBand.upper FBand.lower
  rw [← Real.exp_add, sub_add_cancel]

def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

lemma log_two : logPrime primeTwo ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  norm_num at this
  simpa [logPrime, primeTwo] using this

namespace Fit

variable (H : Fit T)
include H

lemma depth_le (X : Box L) {w} (hw : 0 ≤ w) :
    X.upperDepth primeTwo (max (X.mass-w) 0) ≤ shift X := by
  have age := X.pos
  have lo := X.band.lower_pos
  have up := X.band.upper_pos
  unfold Box.upperDepth shift
  calc
    _ ≤ (X.age + X.age * 1) * X.band.upper := by
      gcongr
      · exact max_le (by linarith [H.mass_lt X]) age.le
      · exact log_two
    _ ≤ (X.age + X.age * 1) * (3 * X.band.lower) := by
      rw [upper_eq]
      gcongr
      exact (Real.exp_le_exp.mpr (H.len_lt X).le).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    _ ≤ _ := by nlinarith

lemma capped [Full R] [ETape.DepthAPI] (X : Box L) {w} (hw : 0 ≤ w) :
    Capped (T.S X w) (shift X) := by
  intro x
  rcases H.cases with h | h
  · refine ((ETape.DepthAPI.depthLaws h).d_le primeTwo X w x).trans ?_
    change (↑(rk x * _) : EReal) ≤ _
    rw [mul_comm]
    apply EReal.coe_le_coe
    exact mul_le_mul_of_nonneg_right (H.depth_le X hw) ((len _).sb_nonneg x)
  · have e : x = ⊥ := (h.slotG _ _).onlyCut
    have e' : rk x = 0 := e ▸ (len _).sb_bot _
    rw [e',e]
    simp

lemma cheap : ∃ c, T.Cheap c := by
  rcases H.cases with h | h
  · exact h.price
  · use 0
    intro X w
    have e : (T.S X w).deg = 0 := R.deg_eq_zero_of (h.slot _ _)
    simp [h.mult, e]

lemma neutral {w} (hw : 0 ≤ w) : (T.T w).Neutral := by
  rcases H.cases with h | h
  · exact h.neutral hw
  · refine ⟨R.deg_eq_zero_of (h.tape _), fun x => ?_⟩
    have e : x = ⊥ := (h.tapeG _).onlyCut
    simp [e]

lemma tariff_slot {c} (hc : T.Cheap c) (X : Box L) {w v} (hw : w = X.age * v) :
    Covers (T.S X w) (shift X) ⊤ (budget X T.mult (tariff c v X.band.len)) := by
  apply Covers.top
  rw [H.rankS]
  apply le_trans (add_le_add (hc X w) le_rfl)
  apply le_of_eq
  unfold shift budget Box.mass Box.moment FBand.moment tariff
  rw [upper_eq,hw]
  ring

lemma ev_mass [Full R] [ETape.RankAPI] (X : Box L) {w} (hw : X.mass = w) :
    (T.evG X w).IsIso := by
  subst w
  rcases H.cases with h | h
  · have e := ETape.RankAPI.rankLaws h
    exact (e.eval_monic le_rfl).isIso (e.eval_epic X.mass_pos.le le_rfl)
  · exact (h.slotG _ _).isoOf (h.tapeG _) _

end Fit

namespace Glyph

variable (H : Fit T) [Full R] [ETape.RankAPI]
variable {x : Glyph t T} {ρ : ℝ} {b : ∀ w, (T.T w).Cut}
include H

lemma Backing.mass (h : x.Backing .full ρ b) (X : t.Frame L) {w} (hw : X.val.mass = w) :
    (T.evG X w).push (x X w) = b w := by
  have m := (H.ev_mass X hw).monic
  have pos : 0 ≤ w := hw ▸ X.val.mass_pos.le
  apply eq_of_le_of_rk_ge (h.ev trivial pos)
  have e : rk ((T.evG X w).push (x X w)) = rk (x X w) := (len _).sb_push_monic m _
  rw [e,h.slot trivial, h.length pos, hw]

variable [ETape.DepthAPI]

lemma Backed.tariff {c} (hc : T.Cheap c) (s : x.Stable .full) (h : x.Backed .full)
    (X : t.Frame L) :
    Covers (T.S X 0) (shift X.val) (x X 0)
      (budget X.val T.mult (htariff c X.val.band.len)) := by
  obtain ⟨ρ,b,h⟩ := h
  let w := X.val.mass
  have hw : 0 ≤ w := X.val.mass_pos.le
  rw [← s primeTwo trivial trivial hw]
  apply Covers.push _ ⟨_,rfl⟩ (H.capped _ hw)

  have e : (T.evG X w).pull (b w) = x X w := by
    rw [← h.mass H X rfl, (H.ev_mass _ rfl).monic.pull_push]
  rw [← e, htariff, budget_add]
  apply Covers.pull (H.tariff_slot hc X rfl) _ ⟨_,rfl⟩
  · exact (Capped.neutral (H.neutral hw)).mono (shift_pos _).le
  · apply (Covers.clear (h.clear hw)).shift
    rw [sub_zero,zero_add]
    have le : rk (b w) ≤ T.mult * w := by
      rw [← H.rankT_top hw]
      exact rk_mono le_top
    apply (mul_le_mul_of_nonneg_left le (shift_pos _).le).trans
    dsimp [w]
    unfold shift budget Box.mass
    apply le_of_eq
    ring

end Glyph

end OAI.NumberTheory.Langlands.GaloisReciprocity
