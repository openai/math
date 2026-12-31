module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chassis
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedFocus
public import OAI.NumberTheory.Langlands.LatticeModifications.Recuts
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.PaletteDefs
public import OAI.NumberTheory.Langlands.PosReal

/-!
# Hardware of a chip

Physical rows on each leaf, rate, blur etc. Paper 4
`rates:design`, `rates:resolutions`, `shell:active`.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Chip

variable (x : Chip) (m : Micro)

/-- Amplitude on a leaf, common to its rows. -/
def leafAmp : m.Leaf → ℝ
  | none => x.amp m
  | some _ => m.workerAmp

lemma leafAmp_pos (l : m.Leaf) : 0 < x.leafAmp m l := by
  cases l <;> rw [leafAmp] <;> positivity

positivity_by leafAmp _ _ _ using leafAmp_pos

end Chip

variable {Leg : Type}

namespace ClockData

variable (c : ClockData Leg) (x : Chip) (m : Micro)

/-- Worker rows, one per (variant, summand, recut). -/
abbrev WorkerRow := c.Variant × c.Summand × m.Recut

variable [Fintype Leg]

/-- Target width of one variant on this worker. -/
def variantWidth (w : m.Worker) : ℝ :=
  x.width * m.frac w / Fintype.card c.Variant

lemma variantWidth_pos (w : m.Worker) : 0 < c.variantWidth x m w := by
  have : 0 < Fintype.card c.Variant := Fintype.card_pos
  unfold variantWidth
  positivity

positivity_by variantWidth _ _ _ _ using variantWidth_pos

/-- Target displayed rate of one worker row. -/
def workerW (w : m.Worker) (j : ℝ) : ℝ :=
  c.variantWidth x m w * m.prob j * exp j / m.workerAmp

lemma workerW_pos (w : m.Worker) (j : ℝ) : 0 < c.workerW x m w j := by
  unfold workerW
  positivity

positivity_by workerW _ _ _ _ _ using workerW_pos

lemma workerW_width (w : m.Worker) (j : ℝ) :
    c.workerW x m w j * m.workerAmp * exp (-j) =
      c.variantWidth x m w * m.prob j := by
  rw [workerW, div_mul_cancel₀ _ m.workerAmp_pos.ne', mul_assoc, ← exp_add,
    add_neg_cancel, exp_zero, mul_one]

/-- Physical rate on a worker row, rational. -/
def workerRate (w : m.Worker) (j : ℝ) : ℚ :=
  m.rate (c.workerW x m w j)

lemma workerRate_pos (w : m.Worker) (j : ℝ) :
    0 < c.workerRate x m w j :=
  m.rate_pos _

positivity_by workerRate _ _ _ _ _ using workerRate_pos

end ClockData

namespace Chassis

variable {c : ClockData Leg} (h : Chassis c) (x : Chip) (m : Micro)

/-- Scanner rows: `.inl` = smooth, `.inr none` = detector, `.inr (some _)` = oscillator. -/
abbrev ScannerRow := Fin h.g ⊕ Option c.Osc

/-- Rows on a leaf. -/
abbrev Row : m.Leaf → Type
  | none => h.ScannerRow
  | some _ => c.WorkerRow m

instance rowFin [Fintype Leg] : ∀ l, Fintype (h.Row m l)
  | none => inferInstanceAs (Fintype h.ScannerRow)
  | some _ => inferInstanceAs (Fintype (c.WorkerRow m))

/-- Which summand? -/
abbrev summand : ∀ l, h.Row m l → c.Summand
  | none, .inl _ => none
  | none, .inr none => none
  | none, .inr (some a) => c.reads a.1
  | some _, r => r.2.1

/-- Axes for a row. -/
abbrev Axis (l) (r : h.Row m l) := h.Ax (h.summand m l r)

/-- Worker variant. Base on scanner. -/
def variant : ∀ l, h.Row m l → c.Variant
  | none, _ => none
  | some _, r => r.1

/-- Recut. -/
def shift : ∀ l, h.Row m l → ℝ
  | none, _ => 0
  | some _, r => r.2.2.val

lemma shift_mem (l) (r : h.Row m l) :
    h.shift m l r ∈ m.recuts := by
  cases l with
  | none => exact m.zero_mem_recuts
  | some _ => exact r.2.2.property

section Rate
variable [Fintype Leg]

/-- Target displayed rate. -/
def target : ∀ l, h.Row m l → ℝ
  | none, .inl _ => x.smoothW m
  | none, .inr none => x.detW m
  | none, .inr (some _) => x.oscW m
  | some w, r => c.workerW x m w r.2.2.val

lemma target_pos (l) (r : h.Row m l) :
    0 < h.target x m l r := by
  unfold target
  split <;> positivity

positivity_by target _ _ _ _ _ using target_pos

/-- Physical rate, rational. -/
def rateQ (l) (r : h.Row m l) : ℚ :=
  m.rate (h.target x m l r)

lemma rateQ_pos (l) (r : h.Row m l) :
    0 < h.rateQ x m l r :=
  m.rate_pos _

positivity_by rateQ _ _ _ _ _ using rateQ_pos

lemma rateQ_worker (w : m.Worker) (r : c.WorkerRow m) :
    h.rateQ x m (some w) r = c.workerRate x m w r.2.2.val := rfl

/-- Physical rate. -/
def rate (l) (r : h.Row m l) : PosReal :=
  ⟨h.rateQ x m l r, by positivity⟩

/-- Displayed rate. -/
def wt (l) (r : h.Row m l) : ℝ :=
  m.wt (h.target x m l r)

lemma wt_eq (l) (r : h.Row m l) :
    h.wt x m l r = m.M ^ 2 * (h.rate x m l r).val := rfl

lemma wt_pos (l) (r : h.Row m l) :
    0 < h.wt x m l r :=
  m.wt_pos _

positivity_by wt _ _ _ _ _ using wt_pos
end Rate

/-- Blur. -/
def blur : ∀ l (r : h.Row m l), h.Axis m l r → ℝ
  | none, .inl i, a => if a = h.dst i then m.smoothBlur else m.ordinaryBlur
  | none, .inr none, _ => m.detBlur
  | none, .inr (some _), _ => m.oscBlur
  | some w, _, _ => if w.2 then m.finerBlur else m.ordinaryBlur

lemma blur_pos (l) (r : h.Row m l) (a : h.Axis m l r) :
    0 < h.blur m l r a := by
  unfold blur
  split <;> positivity

positivity_by blur _ _ _ _ _ using blur_pos

end Chassis

end OAI.NumberTheory.Langlands.LatticeModifications
