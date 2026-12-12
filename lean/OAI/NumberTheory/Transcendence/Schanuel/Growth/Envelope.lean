module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs

/-!
# Proof tools: dry-out between narrow stops

The relative clip cuts any object down to a thin neighborhood of another.
Compared to the original object it only sees D at shifted temperatures.

We also work with an envelope, the real supremum of shifted D, when
bounded.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open scoped Alphabet
variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts] [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {l u s : ℝ} {x y : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

/-- Clip x between narrow stops around y. -/
@[expose] def dry (x y : LimitState B X) (s : ℝ) : LimitState B X :=
  (x ⊔ y.shift (-s)) ⊓ y.shift s

theorem le_dry (hs : 0 ≤ s) : y.shift (-s) ≤ dry x y s :=
  le_inf le_sup_right (shift_mono_right y (by linarith))

theorem dry_le : dry x y s ≤ y.shift s := inf_le_right

theorem Band.dry (hx : Band l u x) (hy : Band l u y) (hs : 0 ≤ s) : Band l u (LimitState.dry x y s) :=
  ⟨hx.ordered,
   le_inf (hx.lower.trans le_sup_left) (hy.lower.trans (le_shift _ hs)),
   inf_le_left.trans (sup_le hx.upper ((shift_le _ (neg_nonpos.mpr hs)).trans hy.upper))⟩

theorem D_dry (hs : 0 ≤ s) : D (dry x y s) x = D (y.shift (-s)) x := by
  refine le_antisymm ?_ (D_mono_left (le_dry hs) _)
  refine (D_mono_left inf_le_left x).trans ?_
  rw [sup_comm, D_sup_left_of_le le_rfl]

theorem D_to_dry : D x (dry x y s) = D (x.shift (-s)) y := by
  rw [dry, inf_comm, D_inf_right_of_le le_sup_left,
    ← D_shift _ _ (-s), shift_neg_cancel]

theorem D_dry_le (hs : 0 ≤ s) : D (dry x y s) y ≤ D x y := by
  refine (D_mono_left inf_le_left y).trans ?_
  rw [D_sup_left_of_le (shift_le y (neg_nonpos.mpr hs))]

theorem D_to_dry_le (hs : 0 ≤ s) : D y (dry x y s) ≤ D y x := by
  rw [dry, D_inf_right_of_le (le_shift y hs)]
  exact D_anti_right le_sup_left _

theorem shifted_triangle (x y z : LimitState B X) (s t : ℝ) :
    D (x.shift (-(s+t))) z ≤ D (x.shift (-s)) y + D (y.shift (-t)) z := by
  rw [neg_add, ← shift_shift]
  simpa using D_triangle ((x.shift (-s)).shift (-t)) (y.shift (-t)) z

structure Envelope (x y : LimitState B X) (L : ℝ) : Prop where
  bound (s : ℝ) (hs : 0 < s) : D (x.shift (-s)) y ≤ ofR L
  approx (ε : ℝ) (hε : 0 < ε) : ∃ s > (0:ℝ), ofR L ≤ D (x.shift (-s)) y + ofR ε

theorem exists_envelope (h : ∃ c, ∀ s > (0:ℝ), D (x.shift (-s)) y ≤ ofR c) :
    ∃ L, Envelope x y L := by
  let S := {c | ∀ s > (0:ℝ), D (x.shift (-s)) y ≤ ofR c}
  have hs : S.Nonempty := h
  have hb : BddBelow S :=
    ⟨0, fun _ hc => (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
        ((map_zero _).trans_le ((D_nonneg ..).trans (hc 1 one_pos)))⟩
  refine ⟨sInf S, ?_, ?_⟩
  · intro s hs'
    rw [← (x.shift _).represents.D_eq y.represents, ← trim_const]
    apply trim_gap
    intro ε hε
    obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hε)
    rw [trim_const, ← map_add]
    exact le_trans (((x.shift _).represents.D_eq y.represents).trans_le (hc s hs'))
      ((algebraMap_strictMono _).monotone hc'.le)
  · intro ε hε
    by_contra! hn
    apply (sub_lt_self (sInf S) hε).not_ge
    apply csInf_le hb
    intro s hs'
    rw [map_sub, le_sub_iff_add_le]
    exact (hn s hs').le

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
