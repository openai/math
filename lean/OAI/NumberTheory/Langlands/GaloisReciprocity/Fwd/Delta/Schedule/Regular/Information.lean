module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Gain
import Mathlib.Tactic.LinearCombination

/-!
# Information laws

For a regular schedule, information is a supermodular gain, and obeys
multi-test bounds via the submodularity defect between tests.
-/

public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular

variable {ι L : Type*} [CompleteLattice L] [Ranked L]
  {s : Schedule ι L} (hs : s.Regular)

include hs

theorem cap_congr {x y : ι → L}
    (hxy : ∀ᶠ i in (s.ultra : Filter ι), x i = y i) :
    s.cap x = s.cap y :=
  le_antisymm (hs.cap_mono (hxy.mono fun _ => le_of_eq))
    (hs.cap_mono (hxy.mono fun _ => ge_of_eq))

theorem delta_top (x : ι → L) : s.delta x ⊤ = s.cap x := by
  simp only [delta, sup_top_eq, hs.cap_const, add_sub_cancel_right]

theorem delta_mono {x y : ι → L}
    (hxy : ∀ᶠ i in (s.ultra : Filter ι), x i ≤ y i) (v : L) :
    s.delta x v ≤ s.delta y v := by
  have h₁ : s.cap x ≤ s.cap (fun i => y i ⊓ (x i ⊔ v)) :=
    hs.cap_mono (hxy.mono fun _ h => le_inf h le_sup_left)
  have h₂ : s.cap (fun i => y i ⊔ v) ≤ s.cap (fun i => y i ⊔ (x i ⊔ v)) :=
    hs.cap_mono (.of_forall fun _ => sup_le_sup le_rfl le_sup_right)
  unfold delta
  linear_combination hs.cap_submod y (fun i => x i ⊔ v) + h₁ + h₂

theorem delta_congr {x y : ι → L}
    (hxy : ∀ᶠ i in (s.ultra : Filter ι), x i = y i) (v : L) :
    s.delta x v = s.delta y v :=
  le_antisymm (hs.delta_mono (hxy.mono fun _ => le_of_eq) v)
    (hs.delta_mono (hxy.mono fun _ => ge_of_eq) v)

theorem delta_le_rk (x : ι → L) (v : L) : s.delta x v ≤ rk v := by
  have h : s.cap x ≤ s.cap (fun i => x i ⊔ v) :=
    hs.cap_mono (.of_forall fun _ => le_sup_left)
  unfold delta
  linear_combination h

theorem delta_gap (x : ι → L) (v w : L) :
    s.delta x v ≤ s.delta x w + gap v w := by
  have h₁ : s.cap (fun _ => v ⊓ w) ≤ s.cap (fun i => (x i ⊔ v) ⊓ w) :=
    hs.cap_mono (.of_forall fun _ => inf_le_inf le_sup_right le_rfl)
  have h₂ : s.cap (fun i => x i ⊔ w) ≤ s.cap (fun i => x i ⊔ v ⊔ w) :=
    hs.cap_mono (.of_forall fun _ => sup_le_sup le_sup_left le_rfl)
  unfold delta gap
  linear_combination hs.cap_submod (fun i => x i ⊔ v) (fun _ => w) +
    h₁ + h₂ - hs.cap_const (v ⊓ w) + hs.cap_const w

/-- Joint submodularity: here keeping the meets, suitable for a repeated test
`x = y`. -/
private theorem cap_joint (x y : ι → L) (v w : L) :
    s.cap (fun i => (x i ⊔ y i) ⊔ (v ⊔ w)) +
      s.cap (fun i => (x i ⊔ v) ⊓ (y i ⊔ w)) ≤
    s.cap (fun i => x i ⊔ v) + s.cap (fun i => y i ⊔ w) := by
  rw [show (fun i => (x i ⊔ y i) ⊔ (v ⊔ w)) =
    (fun i => (x i ⊔ v) ⊔ (y i ⊔ w)) from funext fun _ => by rw [sup_sup_sup_comm]]
  exact hs.cap_submod (fun i => x i ⊔ v) (fun i => y i ⊔ w)

/-- Combining two tests. -/
theorem delta_add (x y : ι → L) (v w : L) :
    s.delta x v + s.delta y w ≤ s.delta (x ⊔ y) (v ⊔ w) +
      (s.cap x + s.cap y - s.cap (x ⊔ y)) := by
  have h : s.cap (fun _ => v ⊓ w) ≤ s.cap (fun i => (x i ⊔ v) ⊓ (y i ⊔ w)) :=
    hs.cap_mono (.of_forall fun _ => inf_le_inf le_sup_right le_sup_right)
  unfold delta
  linear_combination hs.cap_joint x y v w + h -
    hs.cap_const (v ⊓ w) - rk_sup_add_rk_inf v w

variable [CutOK L]

theorem delta_gain (x : ι → L) : Gain (s.delta x) where
  bot := by simp only [delta, rk_bot, sup_bot_eq, add_zero, sub_self]
  lip := ⟨1, zero_le_one, fun v w => by rw [one_mul]; exact hs.delta_gap x v w⟩
  supermod v w := by
    have h : s.cap (fun i => x i ⊔ (v ⊓ w)) ≤ s.cap (fun i => (x i ⊔ v) ⊓ (x i ⊔ w)) :=
      hs.cap_mono (.of_forall fun _ => le_inf
        (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right))
    have hj := hs.cap_joint x x v w
    simp only [sup_idem] at hj
    unfold delta
    linear_combination hj + h - rk_sup_add_rk_inf v w

theorem delta_nonneg (x : ι → L) (v : L) : 0 ≤ s.delta x v :=
  (hs.delta_gain x).bot ▸ (hs.delta_gain x).mono bot_le

theorem delta_sum {κ : Type*} (a : Finset κ) (x : κ → ι → L) (v : κ → L) :
    ∑ j ∈ a, s.delta (x j) (v j) ≤
      s.delta (a.sup x) (a.sup v) + (∑ j ∈ a, s.cap (x j)) - s.cap (a.sup x) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
      have hc : s.cap ⊥ = 0 := (hs.cap_const ⊥).trans rk_bot
      simp only [Finset.sum_empty, Finset.sup_empty, (hs.delta_gain ⊥).bot,
        add_zero, hc, sub_zero, le_rfl]
  | @insert j a hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sup_insert, Finset.sup_insert]
      linear_combination ih + hs.delta_add (x j) (a.sup x) (v j) (a.sup v)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular
