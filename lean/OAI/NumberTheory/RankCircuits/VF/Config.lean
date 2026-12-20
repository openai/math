/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Palette
public import OAI.NumberTheory.RankCircuits.VF.Output
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

/-- Score cap. -/
@[trop_unfold] abbrev amplitude := Q 1100

/-- Coarse precision for forecast. -/
@[trop_unfold] abbrev mist := QS 3300

/-- Strong precision for Dawn outputs (finer than gS). -/
@[trop_unfold] abbrev pin := QS 30000000

/-- Mesh step. -/
@[trop_unfold] abbrev dawnStep := amplitude / Q 3500

/-- Common mesh for VF outputs. -/
def dial : Grain Camp.main.G :=
  Grain.line _ (-amplitude) dawnStep (QN 3500 + QN 3500) (mn := by push_cast; trop)

theorem dial_mesh : dial.HasMesh (-amplitude) amplitude dawnStep dawnStep := by
  have e : amplitude = -amplitude + ((QN 3500 + QN 3500 : ℕˢ) : ℝˢ) * dawnStep := by
    push_cast
    rw [QN_cast]
    unfold dawnStep
    field_simp [(Q_pos 3500).ne']
    ring
  nth_rw 2 [e]
  exact Grain.line_mesh (by trop)

theorem dial_zero : 0 ∈ dial := by
  rw [dial,Grain.line_mem]
  refine ⟨QN 3500,by standardize; omega, ?_⟩
  rw [QN_cast]
  unfold dawnStep
  rw [mul_div_cancel₀ _ (Q_pos 3500).ne', neg_add_cancel]

theorem dial_card : (dial.card : ℝˢ) ≤ Q 3500 + Q 3500 + 1 := by
  unfold dial
  apply Grain.line_card.trans
  push_cast
  exact le_rfl

theorem dial_box {κC : HX.Sig Camp.main.G} {C : HX Camp.main.G κC} {V : C.Obj} {X : V.Flag} (hx : X.On dial) :
    X.box amplitude := by
  have h := hx.within
  rw [dial_mesh.lo,dial_mesh.hi] at h
  exact h

/-- Section width solidly within pin. -/
@[trop_unfold] def Sized (x : ℝˢ) :=
  0 < x ∧ pin.Mod x ∧ pin.Mod x⁻¹

/-- Wide section: normalized laws apply here. -/
@[trop_unfold] def Wide (x : ℝˢ) :=
  wickRatio * Q 1000001 ≤ x ∧ pin.Mod x

theorem Wide.sized {x} (h : Wide x) : Sized x := by trop

/-- Allowance for heights and junction failures. -/
@[internal, trop_unfold] def allowance (s : Slot) :=
  Q 4200 * ((1+s.nu)*(s.mu+wickRatio)+s.self)

end OAI.NumberTheory.RankCircuits.VF
