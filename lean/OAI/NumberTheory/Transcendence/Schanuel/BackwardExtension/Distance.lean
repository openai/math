module

public import OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Admissibility
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.MetricSlope
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic

/-!
# Directed distance under return

Recover the directed distance from the squared distance by the slope inequality and
simultaneous truncated shifts. Equality of these distances transfers resolution of
intervals.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Growth.LimitState

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y a : LimitState B X}

/-- One-sided derivative comparison. The soft point gives the lower slope bound. -/
lemma Soft.comparison (h : Soft a x) (hx : x ≤ a) (hy : y ≤ a)
    (diff : ∀ t : ℝ, 0 < t →
      sq a x - sq a (a ⊓ shift x t) ≤ sq a y - sq a (a ⊓ shift y t)) :
    D a x ≤ D a y := by
  rw [← a.represents.D_eq x.represents, ← a.represents.D_eq y.represents]
  apply trim_gap
  intro ε hε
  change a.rep.D x.rep ≤ a.rep.D y.rep + _
  rw [a.represents.D_eq x.represents, a.represents.D_eq y.represents]
  obtain ⟨t,ht,p⟩ := h ε hε
  rw [fee_via_inf ht.le, inf_eq_right.mpr hx] at p
  exact (D_triangle ..).trans (add_le_add
    (le_of_mul_le_mul_left (((slope hx ht.le).1.trans (diff t ht)).trans
      (slope hy ht.le).2) (by positivity)) p)

end Growth.LimitState

namespace BackwardExtension

open Growth.LimitState Register Return

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}
variable {x y x' y' : Register M.toScaledFamily n α}

def Balance (M : DigitScale ι) [∀ i, (M.arena i).Buffered] (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ {n : ι → ℕ} {α : Type} [Finite α] {x y : Register M.toScaledFamily n α}, AdmissiblePair s x y →
    sq (anchor _ _ 1) x = sq (anchor _ _ 1) y

local notation "H" => anchor _ _ 1

lemma AdmissibleState.shift {t : ℝ} (hx : AdmissibleState x) (ht : 0 ≤ t) :
    AdmissibleState (H ⊓ LimitState.shift x t) :=
  hx.above (le_inf hx.band.upper (le_shift _ ht)) inf_le_left

variable [Return.Facts]

lemma AdmissiblePair.shift {t : ℝ} (h : AdmissiblePair s x y) (ht : 0 ≤ t) :
    AdmissiblePair s (H ⊓ LimitState.shift x t) (H ⊓ LimitState.shift y t) :=
  ⟨h.left.shift ht, h.right.shift ht, by
    rw [pair_inf,pair_anchor,← shift_pair]
    exact ((firm_anchor _ _).inf (h.firm.shift _)).fast⟩

variable (e : Balance M s)
include e

lemma Balance.hot (h : AdmissiblePair s x y) : D H x = D H y := by
  refine le_antisymm
    (h.left.here.normal.soft.comparison h.left.band.upper h.right.band.upper ?_)
    (h.right.here.normal.soft.comparison h.right.band.upper h.left.band.upper ?_) <;>
    exact fun _ ht => by rw [e h, e (h.shift ht.le)]

lemma Balance.length (h : AdmissiblePair s x y) : x.length = y.length := by
  have g := e.hot h
  rw [D_of_le h.left.band.upper,D_of_le h.right.band.upper] at g
  exact sub_right_injective g

lemma Balance.match_D (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') : D x x' = D y y' := by
  rw [D_via_inf,D_via_inf,e.length h,e.length (h.inf h')]

lemma Balance.le (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') :
    x ≤ x' ↔ y ≤ y' := by
  rw [LimitState.le_def, LimitState.le_def, e.match_D h h']

lemma Balance.eq (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') :
    x = x' ↔ y = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, e.le h h', e.le h' h]

open Signs

lemma Balance.resolved {a b a' b' : FullRegister M α}
    (n0 : M.N ≤ n) (n1 : n ≤ M.width)
    (h : AdmissiblePair s (highBits n a) (highBits n b))
    (h' : AdmissiblePair s (highBits n a') (highBits n b'))
    (ha : a ≤ a') (hb : b ≤ b') :
    Resolved a a' ↔ Resolved b b' := by
  rw [resolved_iff_high ha,resolved_iff_high hb]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro c
  have w : M.width - cut M c ≤ n :=
    le_trans (fun i => Nat.sub_le_iff_le_add.mpr
      (Nat.add_le_add_left (N_le_cut M c i) (M.N i))) n0
  simpa only [highBits_highBits n1 w] using e.eq (h.highBits w) (h'.highBits w)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
