module
public import OAI.NumberTheory.RankCircuits.Igneous.Giant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

/-- Auxiliary size parameters for actor page. -/
structure RadioCfg where
  echoes : ℕ
  flips : ℕ
  slips : ℕ
  rooms : ℕ
  aepBatch : ℕ
  replicas : ℕ
  dirty : ℕ

def radioCfg : Hy RadioCfg :=
  ★[e := QN 890, f := QN 975, s := QN 1100000, r := QN 995,
    b := QN 1400000, n := SlackN 690000000, d := QN 50000](⟨e, f, s, r, b, n, d⟩)

/-- Slot dimensions in standard combinatorial terms. -/
structure Rack where
  levels : ℕ
  copies : ℕ
  markers : ℕ
  breadth : ℕ
  width : ℕ
  /-- Cold-group channel width for Deck. -/
  batch : ℕ
  radio : RadioCfg

namespace Rack
variable (r : Rack)

/-- Deck level, counted from 0 (coarser grid as level increases). -/
abbrev Level := Fin r.levels
abbrev Copy := Fin r.copies
/-- Orientation bit true for horizontal (over-resolved). -/
abbrev Row := r.Level × Bool × r.Copy

/-- Markers, i.e. principal columns (coordinates in the marker grid);
also indexes physical directions. -/
abbrev Marker := Fin r.markers

/-- Bit temperatures indexed by an integer τ; here τ+1. -/
def slots := 2*r.width + 2
abbrev BitSlot := Fin r.slots
abbrev Mask := Fin r.breadth

/-- Auxiliary columns, an independent radix symbol ("bit") each.
A stack of independent symbol pairs per mask index; most only needed
at the cold end. -/
abbrev Bit := r.BitSlot × r.Mask × Fin r.batch × Bool

abbrev Col := r.Marker ⊕ r.Bit
abbrev Axis := r.Row × r.Col
end Rack

/-- Fixed slot dimensions. One shadow parameter for the whole rack. -/
def rack : Hy Rack :=
  ★[j := JN, c := copiesN, m := mN, b := breadthN,
    w := WN, n := QN 500, r := radioCfg](⟨j, c, m, b, w, n, r⟩)

@[internal] def levelCount : ℕˢ := ★[r := rack](r.levels)
@[internal] def copyCount : ℕˢ := ★[r := rack](r.copies)
@[internal] def markerCount : ℕˢ := ★[r := rack](r.markers)
@[internal] def maskCount : ℕˢ := ★[r := rack](r.breadth)
@[internal] def widthCount : ℕˢ := ★[r := rack](r.width)
@[internal] def batchCount : ℕˢ := ★[r := rack](r.batch)
@[internal] def slotCount : ℕˢ := ★[r := rack](r.slots)

theorem levelCount_eq : levelCount = JN := by
  unfold levelCount rack; standardize; rfl
theorem copyCount_eq : copyCount = copiesN := by
  unfold copyCount rack; standardize; rfl
theorem markerCount_eq : markerCount = mN := by
  unfold markerCount rack; standardize; rfl
theorem maskCount_eq : maskCount = breadthN := by
  unfold maskCount rack; standardize; rfl
theorem widthCount_eq : widthCount = WN := by
  unfold widthCount rack; standardize; rfl
theorem batchCount_eq : batchCount = QN 500 := by
  unfold batchCount rack; standardize; rfl

theorem slotCount_eq : slotCount = 2 * widthCount + 2 := by standardize; rfl

@[scoped trop_trigger NSA.hnatCast] theorem levelCount_cast :
    (levelCount : ℝˢ) = J := by rw [levelCount_eq]; trop
@[scoped trop_trigger NSA.hnatCast] theorem copyCount_cast :
    (copyCount : ℝˢ) = copies := by rw [copyCount_eq]; trop
@[scoped trop_trigger NSA.hnatCast] theorem markerCount_cast :
    (markerCount : ℝˢ) = m := by rw [markerCount_eq]; trop
@[scoped trop_trigger NSA.hnatCast] theorem maskCount_cast :
    (maskCount : ℝˢ) = breadth := by rw [maskCount_eq]; trop
@[scoped trop_trigger NSA.hnatCast] theorem widthCount_cast :
    (widthCount : ℝˢ) = W := by rw [widthCount_eq]; trop
@[scoped trop_trigger NSA.hnatCast] theorem batchCount_cast :
    (batchCount : ℝˢ) = Q 500 := by rw [batchCount_eq]; trop

@[scoped trop_trigger NSA.hnatCast] theorem slotCount_cast :
    (slotCount : ℝˢ) = 2 * W + 2 := by
  rw [← widthCount_cast, slotCount_eq]
  standardize; norm_cast

abbrev Level := HFin levelCount
abbrev Copy := HFin copyCount
abbrev Marker := HFin markerCount
abbrev Mask := HFin maskCount
abbrev Batch := HFin batchCount
abbrev BitSlot := HFin slotCount

abbrev Row := Level ×ᵢ fixed Bool ×ᵢ Copy
abbrev Bit := BitSlot ×ᵢ Mask ×ᵢ Batch ×ᵢ fixed Bool
@[internal] def Col : Obj := ★[r := rack](r.Col)
abbrev Axis := Row ×ᵢ Col

instance : HFinite Col := by standardize; infer_instance

@[internal] def rowLevel (r : Row) : Level := ifst r
@[internal] def rowBit (r : Row) : Hy Bool := ifst (isnd r)
@[internal] def rowCopy (r : Row) : Copy := isnd (isnd r)
@[internal] def bitSlot (b : Bit) : BitSlot := ifst b

@[internal] def row (i : Level) (b : Hy Bool) (c : Copy) : Row := ipair i (ipair b c)

@[internal] def markCol (k : Marker) : Col := ★(Sum.inl k)
@[internal] def bitCol (b : Bit) : Col := ★(Sum.inr b)

section
variable (i : Level) (b : Hy Bool) (c : Copy)

@[simp] theorem rowLevel_row : rowLevel (row i b c) = i := by standardize; rfl
@[simp] theorem rowBit_row : rowBit (row i b c) = b := by standardize; rfl
@[simp] theorem rowCopy_row : rowCopy (row i b c) = c := by standardize; rfl

@[simp] theorem row_eta (r : Row) : row (rowLevel r) (rowBit r) (rowCopy r) = r := by
  standardize; rfl

@[simp] theorem row_inj (i' : Level) (b' : Hy Bool) (c' : Copy) :
    row i b c = row i' b' c' ↔ i = i' ∧ b = b' ∧ c = c' := by standardize; simp
end

theorem col_cases (u : Col) :
    (∃ k : Marker, u = markCol k) ∨ (∃ b : Bit, u = bitCol b) := by
  standardize
  cases u with
  | inl k => exact Or.inl ⟨k,rfl⟩
  | inr b => exact Or.inr ⟨b,rfl⟩

@[simp] theorem markCol_inj {k k' : Marker} :
    markCol k = markCol k' ↔ k = k' := by standardize; simp

@[simp] theorem bitCol_inj {b b' : Bit} :
    bitCol b = bitCol b' ↔ b = b' := by standardize; simp

@[simp] theorem markCol_ne_bitCol (k : Marker) (b : Bit) : markCol k ≠ bitCol b := by
  standardize; simp

theorem row_card : hcard Row = levelCount * (2 * copyCount) := by
  standardize
  simp

theorem col_card : hcard Col = markerCount + slotCount * (maskCount * (batchCount * 2)) := by
  standardize
  simp

theorem row_card_bound : (hcard Row : ℝˢ) < Q 451 := by
  rw [row_card, hnatCast_mul, hnatCast_mul]
  norm_num
  trop

theorem col_card_bound : (hcard Col : ℝˢ) < Q 501 := by
  rw [col_card, hnatCast_add]
  simp only [hnatCast_mul]
  norm_num
  trop

theorem levelCount_pos : 0 < levelCount := by rw [levelCount_eq]; exact QN_pos _
theorem copyCount_pos : 0 < copyCount := by rw [copyCount_eq]; exact QN_pos _
theorem markerCount_pos : 0 < markerCount := by rw [markerCount_eq]; exact powerN_pos ..
theorem slotCount_pos : 0 < slotCount := by rw [slotCount_eq]; standardize; positivity
theorem batchCount_pos : 0 < batchCount := by rw [batchCount_eq]; exact QN_pos _
theorem maskCount_pos : 0 < maskCount := by rw [maskCount_eq]; exact powerN_pos ..

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

private theorem finTests {n : ℕˢ} (h : BelowHorizon n) : Testable (HFin n) := by
  rw [testable_iff_card]
  have e : hcard (HFin n) = n := by standardize; simp
  rw [e]
  trop

instance : Testable Level := finTests (by trop)
instance : Testable Copy := finTests (by trop)
instance : Testable Marker := finTests (by trop)
instance : Testable Mask := finTests (by trop)
instance : Testable Batch := finTests (by trop)
instance : Testable BitSlot := finTests (by trop)

instance : Testable Col := by
  rw [testable_iff_card]
  have : 0 ≤ (hcard Col : ℝˢ) := by standardize; positivity
  trop [col_card_bound]

instance : Testable (fixed Bool) := by
  rw [testable_iff_card]
  have c : (hcard (fixed Bool) : ℝˢ) = 2 := by standardize; simp
  trop

example : Testable Row := inferInstance
example : Testable Bit := inferInstance

end OAI.NumberTheory.RankCircuits.Igneous
