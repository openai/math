module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Temperatures
public import OAI.NumberTheory.RankCircuits.SQ.Trio

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


/-- Parameters in a VF sweep other than target flags. -/
structure Pair where
  L : Bool → Slot
  low (i) : Low (L i)

@[trop_unfold] abbrev αH := wickRatio / hiSlot.mu
@[trop_unfold] abbrev weight := Q 4000
@[trop_unfold] abbrev αL (s : Slot) := weight / s.nu
@[trop_unfold] abbrev tilt := (Q 3400)⁻¹

@[trop_unfold] abbrev lever := tilt / wickRatio

variable [PlaceAPI]

abbrev trio (z : Archive) (p : Pair) : z.vf.Trio where
  H := hiSlot
  L := p.L
  A := amplitude
  κ := tilt
  αH := αH
  αL i := αL (p.L i)
  goodH := by xtrop
  goodL i := by xtrop only [(p.low i).good]
  cross i := z.poolCross (p.low i)
  cap := cap_live z
  one := by xtrop
  tilt := by xtrop
  coefH := by xtrop
  coefL i := by xtrop only [p.low i]
  activeH := by xtrop
  activeL i := by xtrop only [p.low i]

open SQ.Setup.Trio

variable (z : Archive) (p : Pair)

theorem trio_C : (trio z p).C ≤ Q 4100 := by
  simp only [C,pH,pL,both]
  xtrop only [p.low false,p.low true]

theorem error_small : (trio z p).error ≺ₐ[mist.v] wickRatio := by
  simp only [error,pH,pL,both]
  have speeds : mist ≤ gS ∧ mist.Mod amplitude ∧ mist.Tiny tilt ∧ gS.Mod weight := by xtrop
  have high : gS.Tiny hiSlot.nu ∧ gS.Tiny αH := by xtrop
  have low {s} (l : Low s) : gS.Tiny s.nu⁻¹ ∧ s.mu ≺ₐ[gS.v] wickRatio := by xtrop
  have tx : z.vf.tax hiSlot ≺ₐ[gS.v] hiSlot.mu := by
    have t : z.vf.tax hiSlot ≺ₐ[brisk.v] hiSlot.mu := (z.hReg low0_low).tax_small
    trop -triggers only [t,gS_brisk]
  have ty {s} (l : Low s) : z.vf.tax s ≺ₐ[gS.v] wickRatio * s.nu := by
    have t : z.vf.tax s ≺ₐ[brisk.v] wickRatio * s.nu := (z.lReg l).tax_small
    trop -triggers only [t,gS_brisk]
  trop -triggers only [speeds,high,tx,
    low (p.low false),ty (p.low false),Archive.pool_error (p.low false),
    low (p.low true),ty (p.low true),Archive.pool_error (p.low true)]

end OAI.NumberTheory.RankCircuits.VF.Forge
