module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tile

/-!
# Voicing a score in a larger choir
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Crystal.Singer
open scoped Classical
set_option autoImplicit false

variable {ι κ μ : Type}

/-- Lift to a larger choir, with backup voice f on other axes. -/
def voice (e : κ ↪ ι) (f : ι → ℝ) (s : κ → ℝ) : ι → ℝ :=
  Function.extend e s f

section
variable (e : κ ↪ ι) (f : ι → ℝ)

@[simp] lemma voice_apply (s) (k) : voice e f s (e k) = s k :=
  e.injective.extend_apply _ _ _

lemma voice_else (s) {i} (h : i ∉ Set.range e) : voice e f s i = f i := by
  unfold voice Function.extend
  exact dite_eq_right h

lemma voice_mono : Monotone (voice e f) := by
  intro x y h i
  by_cases g : i ∈ Set.range e
  · rcases g with ⟨_, rfl⟩
    simp only [voice_apply]
    exact h _
  · rw [voice_else _ _ _ g, voice_else _ _ _ g]

@[simp] lemma voice_zero : voice e 0 0 = 0 := by
  funext i
  by_cases g : i ∈ Set.range e
  · rcases g with ⟨_, rfl⟩
    simp
  · exact voice_else _ _ _ g
end

def Spare (e : κ ↪ ι) (r : μ ↪ ι) :=
  ∀ j, r j ∉ Set.range e

variable [DecidableEq ι] (e : κ ↪ ι) (f : ι → ℝ)
    {b : Box κ} (hb : b.Valid)

/-- The trips in the larger choir. -/
def voiceBox : Trips ι where
  used := b.across.map e
  lo := voice e f b.lo
  hi := voice e f b.hi
  up i hi := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    simpa only [voice_apply] using hb.2 _ hk

lemma voiceBox_step (k) :
    (voiceBox e f hb).step (e k) = voice e f (b.call k) := by
  unfold Trips.step voiceBox Box.call
  dsimp
  funext i
  by_cases g : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := g
    by_cases jk : j = k
    · subst j; simp
    · rw [Function.update_of_ne (e.injective.ne jk), voice_apply, voice_apply,
        Function.update_of_ne jk]
  · have ne : i ≠ e k := ne_of_mem_of_not_mem (Set.mem_range_self _) g |>.symm
    rw [Function.update_of_ne ne, voice_else _ _ _ g, voice_else _ _ _ g]

lemma voiceBox_charge (p) (k) :
    (voiceBox e f hb).charge p (e k) = b.share k (p (e k)) := by
  simp [Trips.charge, voiceBox, Box.share]

lemma voiceBox_else (p) {i} (h : i ∉ Set.range e) :
    (voiceBox e f hb).charge p i = (p i).atGap (f i) := by
  have g : i ∉ (voiceBox e f hb).used := by
    rintro hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    exact h ⟨_, rfl⟩
  rw [Trips.charge, ite_eq_right g]
  exact congrArg _ (voice_else _ _ _ h)

lemma Trips.charge_le (w : Trips ι) (p : ι → Pitch) (i) : w.charge p i ≤ 1 := by
  unfold Trips.charge
  split
  · exact (sub_le_self _ (Pitch.nonneg ..)).trans (Pitch.le_one ..)
  · exact Pitch.le_one ..

variable [Fintype κ]

lemma Trips.reserve (w : Trips ι) (p : ι → Pitch)
    {A B : Finset ι} (h : B ⊆ A) :
    ∏ i ∈ A, w.charge p i ≤ ∏ i ∈ B, w.charge p i := by
  rw [← Finset.prod_sdiff h]
  exact mul_le_of_le_one_left
    (Finset.prod_nonneg (fun i _ => w.charge_nonneg ..))
    (Finset.prod_le_one₀ (fun i _ => w.charge_nonneg ..) (fun i _ => w.charge_le ..))

lemma voiceBox_bill (p) {A} (ea : ∀ k, e k ∈ A) :
    ∏ i ∈ A, (voiceBox e f hb).charge p i ≤ b.bill (p ∘ e) := by
  refine ((voiceBox e f hb).reserve p (B := Finset.univ.map e) ?_).trans_eq ?_
  · intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    exact ea k
  · simp [voiceBox_charge, Box.bill]

lemma voiceBox_spare [Fintype μ] (p) {A} (ea : ∀ k, e k ∈ A)
    {r : μ ↪ ι} (ra : ∀ j, r j ∈ A) (d : Spare e r) :
    ∏ i ∈ A, (voiceBox e f hb).charge p i ≤
      (∏ j, (p (r j)).atGap (f (r j))) * b.bill (p ∘ e) := by
  refine ((voiceBox e f hb).reserve p
    (B := Finset.univ.map r ∪ Finset.univ.map e) ?_).trans_eq ?_
  · intro i hi
    simp only [Finset.mem_union, Finset.mem_map] at hi
    rcases hi with ⟨j, -, rfl⟩ | ⟨k, -, rfl⟩
    · exact ra j
    · exact ea k
  · rw [Finset.prod_union]
    · simp [voiceBox_charge, voiceBox_else _ _ _ _ (d _), Box.bill]
    · apply Finset.disjoint_left.mpr
      intro i hi gi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨k, -, eq⟩ := Finset.mem_map.mp gi
      exact d _ ⟨_, eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
