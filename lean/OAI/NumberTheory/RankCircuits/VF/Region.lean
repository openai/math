/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Pool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

/-- Precision for brisk cuts. -/
@[trop_unfold] abbrev brisk := QS 1100000

inductive Flank
| low
| high

/-- Side of a VF pool. Varying low slot s, fixed z and flank. -/
structure Region (z : Archive) (a : Flank) where
  /-- Low slot of the pool (even on high side). -/
  s : Slot
  low : Low s

namespace Region
variable {a : Flank} {z : Archive}

instance : Law (Region z a) (Output.fiber Slot) := Law.pull s

instance : AllLegal (Region z a) := ⟨fun r => by exact legal_all r.s⟩

@[legal] theorem legal_s : Legal (@s z a) := by
  legal_intro I r hr
  exact hr

@[legal] theorem legal_mk : Legal (@mk z a) := by
  legal_intro I s hs l hl
  exact hs

variable (r : Region z a)

/-- Carrier slot, low or high. -/
def slot : Slot :=
  match a, r with
  | .low, r => r.s
  | .high, _ => hiSlot

@[legal] theorem legal_slot : Legal (slot (z:=z) (a:=a)) := by
  cases a
  · exact legal_s
  · change Legal (fun _ => hiSlot); legal

/-- Charge unit. -/
def unit : ℝˢ :=
  match a, r with
  | .low, r => wickRatio * r.s.nu
  | .high, _ => hiSlot.mu

@[legal] theorem legal_unit : Legal (unit (z:=z) (a:=a)) := by
  legal_intro I x hx
  cases a <;> simp only [unit] <;> legal

theorem slot_good : r.slot.Good pin := by
  cases a
  · change r.s.Good pin; trop [r.low.good]
  · change hiSlot.Good pin; trop

theorem unit_ok : 0 < r.unit ∧ pin.Mod r.unit ∧ pin.Mod r.unit⁻¹ := by
  cases a
  · simp only [unit]; trop [r.low.good]
  · simp only [unit]; trop

/-- Residue charge unit. -/
def base := z.main.G.res' r.unit (by trop only [r.unit_ok])

@[legal] theorem legal_base : Legal (base (z:=z) (a:=a)) := by
  legal_intro I x hx
  unfold base
  legal

theorem base_pos : 0 < r.base := by unfold base; rtrop only [r.unit_ok]


/-- Pool projection on this side. -/
def send : CutMap (z.main.X r.slot) (z.main.pool r.s hiSlot) :=
  match a, r with
  | .low, r => z.main.poolLow r.s hiSlot
  | .high, r => z.main.poolHigh r.s hiSlot

@[legal] theorem legal_send : Legal (fun r : Region z a => r.send) := by
  legal_intro I x hx
  cases a <;> simp only [send] <;> legal

variable [PlaceAPI]

abbrev body := z.vf.body r.slot 0

@[legal] theorem legal_body : Legal (fun r : Region z a => r.body) := by unfold body; legal

/-- Normalized expense of a cut. -/
def expense (U) := -r.body.d U / r.base

/-- Normalized charge of a flag (= highCost or lowCost respectively). -/
def charge (X) := -r.body.dg X / r.base

@[legal] theorem legal_expense : Legal (fun r : Region z a => r.expense) := by
  unfold expense
  simp only [div_eq_mul_inv]
  change Legal (fun r : Region z a => fun X => -r.body.d X * Scale.invNZ r.base r.base_pos.ne')
  legal

@[legal] theorem legal_charge : Legal (fun r : Region z a => r.charge) := by
  unfold charge
  simp only [div_eq_mul_inv]
  change Legal (fun r : Region z a => fun X => -r.body.dg X * Scale.invNZ r.base r.base_pos.ne')
  legal

theorem charge_eq (X) : r.charge X = X.lift r.expense := by
  unfold charge expense
  rw [Flag.lift_div _ _ _,Flag.lift_neg _ _]
  rfl

/-- Affordable at brisk precision. -/
@[trop_unfold] def Brisk (U) := brisk.Mod (r.expense U).val

end Region

end OAI.NumberTheory.RankCircuits.VF

namespace OAI.NumberTheory.RankCircuits.Archive

open NSA VF Square Igneous

variable (z : Archive) {s : Slot}

abbrev lReg (l : Low s) : Region z .low := ⟨s,l⟩
abbrev hReg (l : Low s) : Region z .high := ⟨s,l⟩

@[legal] theorem legal_lReg : NSA.Legal (@lReg z) := by unfold lReg; legal
@[legal] theorem legal_hReg : NSA.Legal (@hReg z) := by unfold hReg; legal

end OAI.NumberTheory.RankCircuits.Archive
