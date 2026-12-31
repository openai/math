module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPaint

/-!
# Sensors for warming a step

The price is (minus) a log determinant. The Sensor notation encapsulates:

* the actual cell (the lens),
* the meromorphic matrix on pickup coordinates,
* the Smith cell and weights,
* the switch to analytically cleared columns, and
* exact matching of paintings after flattening.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open _root_.OAI.NumberTheory.Langlands.Witt Fr Digit Real Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "V" => ι → FrameC p
local notation "Mod" => Submodule (AinfC p) (ι → FrameC p)
local notation "inc" => algebraMap A R

structure Sensor (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] where
  lens : Lens p ι
  mat : GL lens.pick lens.L

namespace Sensor

variable (s : Sensor p ι)

def price := Smith.price s.mat
def Fee (b : ℝ) := Smith.Fee s.mat b

def split := Smith.split s.mat

def q (i : ι) :=
  if h : i ∈ s.lens.pick then s.split.q ⟨i, h⟩ else 0

lemma q_val (i : s.lens.pick) : s.q i = s.split.q i := dite_eq_left i.prop

def cell : Cell p ι :=
  s.lens.rotate (s.lens.lift s.split.u s.split.left).choose

lemma shows : s.lens.Shows s.split.u s.cell.frame.val.col :=
  (s.lens.lift s.split.u s.split.left).choose_spec.1

lemma deck_frame : deck s.cell.frame = deck s.lens.frame :=
  (s.lens.lift s.split.u s.split.left).choose_spec.2.1

lemma deck_lower : deck s.cell.lower = deck s.lens.cell.lower :=
  (s.lens.lift s.split.u s.split.left).choose_spec.2.2

lemma fit : s.cell.Fit := ⟨s.lens.fit.integral, s.lens.fit.ord⟩

lemma deep : ∃ d > 0, s.cell.factor.val - p ∈ Fr.ideal p d := s.lens.deep

lemma sum_q : ∑ i ∈ s.cell.pick, s.q i = s.price :=
  calc
    _ = ∑ i : s.lens.pick, s.q i := (Finset.sum_attach _ _).symm
    _ = _ := by simp only [q_val]; exact s.split.sum_q

private lemma card_le : (Fintype.card s.lens.pick : ℝ) ≤ Fintype.card ι := by
  exact_mod_cast Fintype.card_le_of_injective _ (Subtype.val_injective (p:= (· ∈ s.lens.pick)))

variable {s} {b : ℝ}

lemma Fee.q_le (h : s.Fee b) (hb : 0 ≤ b) (i : ι) : |s.q i| ≤ b := by
  unfold q
  split
  · exact s.split.bound h _
  · simpa using hb

lemma Fee.price_le (h : s.Fee b) (hb : 0 ≤ b) : |s.price| ≤ Fintype.card ι * b :=
  (Smith.Fee.price_le h).trans (mul_le_mul_of_nonneg_right s.card_le hb)

/-- Clearance by depth b, giving accessible columns. -/
def Reads (s : Sensor p ι) (b : ℝ) (v : ι → (V)) :=
  ∃ z : s.lens.L, ‖z‖ = exp (-b) ∧
    ∀ i : s.lens.pick, s.lens.Sees (v i) (z • s.mat.val.col i)

lemma Reads.in_deck {v} (h : s.Reads b v) (i : ι) (hi : i ∈ s.cell.pick) :
    v i ∈ deck s.cell.frame := by
  obtain ⟨_, _, hv⟩ := h
  rw [s.deck_frame]
  exact (hv ⟨i, hi⟩).mem

lemma Reads.switch {v} (h : s.Reads b v) (D : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hq : ∀ i ∈ s.cell.pick, a ≤ D + s.q i) (hb : a ≤ D - b)
    {M : Mod} (hm : lag a (deck s.cell.lower) ≤ M) :
    s.cell.paint (fun i => D + s.q i) ⊔ M =
      ink s.cell.pick v (fun _ => D - b) ⊔ M := by
  obtain ⟨z, hz, hv⟩ := h
  let z' := Units.mk0 z (norm_pos_iff.mp (hz.symm ▸ exp_pos _))
  let k := GeneralLinearGroup.scalar _ z' * s.mat
  have he : k.val = z • s.mat.val := by
    ext i j
    change (diagonal (fun _ : s.lens.pick => z) * s.mat.val) i j = z * s.mat.val i j
    rw [diagonal_mul]
  have hv' : s.lens.Shows k v := by
    intro i
    rw [he]
    exact hv i
  rw [s.deck_lower] at hm
  refine s.shows.switch hv' ha hq (fun _ _ => hb) ?_ hm
  simp only [q_val]
  exact (s.split.box D).symm.trans (Smith.EqualBox.clear hz he D).symm

/-- Same pickup coordinates and a relative fee. -/
inductive Near (b : ℝ) : Sensor p ι → Sensor p ι → Prop
  | mk {l : Lens p ι} {x y : GL l.pick l.L} (h : Smith.Fee (x⁻¹ * y) b) :
      Near b ⟨l, x⟩ ⟨l, y⟩

variable {t : Sensor p ι}

lemma Near.lens_eq (h : Near b s t) : s.lens = t.lens := by cases h; rfl
lemma Near.pick (h : Near b s t) : s.cell.pick = t.cell.pick := by cases h; rfl

lemma Near.frame (h : Near b s t) : deck s.cell.frame = deck t.cell.frame := by
  rw [s.deck_frame, t.deck_frame, h.lens_eq]

lemma Near.lower (h : Near b s t) : deck s.cell.lower = deck t.cell.lower := by
  rw [s.deck_lower, t.deck_lower, h.lens_eq]

lemma Near.mono {b' : ℝ} (h : Near b s t) (le : b ≤ b') : Near b' s t := by
  cases h with | mk h => exact .mk (h.mono le)

lemma Near.price_le (h : Near b s t) (hb : 0 ≤ b) :
    |t.price - s.price| ≤ Fintype.card ι * b := by
  have cs := s.card_le
  cases h with
  | mk h =>
    have hp := h.price_le
    rw [Smith.price_mul, Smith.price_inv, add_comm, ← sub_eq_add_neg] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right cs hb)

/-- The two Smith cells coincide at a flattened profile. -/
structure Aligned (s t : Sensor p ι) (F : ℝ → ℝ) : Prop where
  switch (D : ℝ) {a : ℝ} (ha : 0 ≤ a)
      (hs : ∀ i ∈ s.cell.pick, a ≤ D + F (s.q i))
      (ht : ∀ i ∈ t.cell.pick, a ≤ D + F (t.q i))
      {M : Mod} (hm : lag a (deck s.cell.lower) ≤ M) :
    s.cell.paint (fun i => D + F (s.q i)) ⊔ M =
      t.cell.paint (fun i => D + F (t.q i)) ⊔ M

lemma Near.align (h : Near b s t) (hb : 0 ≤ b) :
    ∃ F : ℝ → ℝ, (∀ x, |F x - x| ≤ (2 * Fintype.card ι) * b) ∧ Aligned s t F := by
  cases h with
  | @mk l x y h =>
    let s : Sensor p ι := ⟨l, x⟩
    let t : Sensor p ι := ⟨l, y⟩
    obtain ⟨F, g, k⟩ := Smith.flatten s.split t.split h hb
    refine ⟨F, ?_, show Aligned s t F from ⟨?_⟩⟩
    · exact fun z => (g z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left s.card_le (by norm_num)) hb)
    · intro D a ha hs ht M hm
      rw [s.deck_lower] at hm
      refine s.shows.switch t.shows ha hs ht ?_ hm
      simp only [q_val]
      exact k D

end Sensor

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
