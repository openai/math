module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tile
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Gamma
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Queue

/-! Families of score cells in queue order. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Classical

def gammaPitch (d : ℕ) : Pitch where
  atGap g := gamma d (max g 0)
  anti _ _ gh := sub_nonneg.mp (gamma_drop d (le_max_right _ _) (max_le_max gh le_rfl)).1
  nonneg _ := gamma_nonneg d (le_max_right _ _)
  le_one _ := gamma_le_one d (le_max_right _ _)

lemma gammaPitch_atGap (d : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    (gammaPitch d).atGap g = gamma d g := by
  simp [gammaPitch, max_eq_left hg]

variable {κ α : Type}

lemma Box.Valid.share_nonneg {b : Box κ} (hb : b.Valid) (k) (p) :
    0 ≤ b.share k p := by
  unfold Box.share
  split
  · exact sub_nonneg.mpr (p.anti (hb.2 _ ‹_›))
  · exact p.nonneg _

lemma Box.Valid.bill_nonneg [Fintype κ] {b : Box κ} (hb : b.Valid) (p) :
    0 ≤ b.bill p :=
  Finset.prod_nonneg fun k _ ↦ hb.share_nonneg k _

structure Cells (κ α : Type) where
  box : α → Box κ
  w : α → ℝ
  valid (a) : (box a).Valid
  last : ∃ a, (box a).lo = 0
  across (a k) : k ∈ (box a).across →
    ∃ b, w b < w a ∧ (box b).lo = (box a).call k

namespace Cells

variable (c : Cells κ α)

def s (a : α) := (c.box a).lo

lemma s_nonneg (a : α) : 0 ≤ c.s a := (c.valid a).1

variable [Fintype κ]

def before [Fintype α] (a : α) : Finset (κ → ℝ) :=
  (pred c.w a).image c.s

lemma before_nonneg [Fintype α] (a) : ∀ v ∈ c.before a, 0 ≤ v := by
  intro v hv
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  exact c.s_nonneg b

def mass (d : ℕ) (a : α) := (c.box a).bill fun _ ↦ gammaPitch d

lemma mass_nonneg (d a) : 0 ≤ c.mass d a :=
  (c.valid a).bill_nonneg _

def ensemble (n : Type) [Fintype n] : Cells (n × κ) (n → α) where
  box a :=
    { lo := fun e ↦ (c.box (a e.1)).lo e.2
      hi := fun e ↦ (c.box (a e.1)).hi e.2
      across := {e | e.2 ∈ (c.box (a e.1)).across} }
  w a := ∑ j, c.w (a j)
  valid a :=
    ⟨fun e ↦ (c.valid _).1 e.2, fun e he ↦
      (c.valid _).2 _ (Finset.mem_filter.mp he).2⟩
  last := by
    obtain ⟨a, ha⟩ := c.last
    exact ⟨fun _ ↦ a, funext fun e ↦ congrFun ha e.2⟩
  across a := by
    rintro ⟨j, k⟩ h
    obtain ⟨b, hw, hb⟩ := c.across (a j) k (Finset.mem_filter.mp h).2
    refine ⟨Function.update a j b, ?_, ?_⟩
    · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, by simpa⟩
      by_cases hi : i = j
      · subst i; simpa using hw.le
      · simp [hi]
    · funext ⟨i, l⟩
      by_cases hi : i = j
      · subst i
        by_cases hl : l = k <;> simp [Box.call, hb, hl]
      · simp [Box.call, hi]

lemma ensemble_mass (d : ℕ) {n : Type} [Fintype n] (a : n → α) :
    (c.ensemble n).mass d a = ∏ j, c.mass d (a j) := by
  unfold mass Box.bill
  rw [Fintype.prod_prod_type]
  simp [Box.share, ensemble]

end Cells
end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
