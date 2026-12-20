/- Changed for OAI.NumberTheory.EllipticRank: based on seed Archive.Record, new layout. -/
module
public import OAI.NumberTheory.RankCircuits.Grid.Index
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import OAI.NumberTheory.RankCircuits.Archive.Field
public import OAI.NumberTheory.RankCircuits.Archive.Bands
public import OAI.NumberTheory.RankCircuits.Archive.Pack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square


/-- Fixed archive foundations. -/
structure Filing where
  E : EC.Env
  effective : PNT.Effective
  Spect : Obj.{0}
  [indices : HIdx Spect]
  [nonempty : Nonempty Spect]
  even : Even (hcard Spect)
  spect_mod : gS.Mod (hlog (hcard Spect))
  staff : Staff E
  K0 : ℝˢ
  bound_K0 : 1 ≤ K0 ∧ K0 ≼ 1

namespace Filing
attribute [instance] indices nonempty
attribute [trop_trigger hlog] spect_mod

variable (z : Filing)

abbrev k := field z.E
abbrev job := Igneous.job z.E
abbrev ambient : Ambient where
  k := z.k
  kit := z.staff.kit
  complex := by
    have h := field_complex z.E
    standardize with h; exact h
  K0 := z.K0
  bound_K0 := z.bound_K0

@[trop_trigger NF.kitCost] theorem kit_mod :
    (QS 200).Mod (z.k.kitCost z.staff.kit) := z.staff.kit_mod

-- For this one, explicit `trop [z.rd_mod]` when needed, as
-- `z.k` depends only on `z.E`.
theorem rd_mod : (QS 200).Mod z.k.rd := z.staff.rd_mod

abbrev paramsAt (s : Camp) (L : Obj.{0}) [HFinite L] [Nonempty L] : Params where
  toAmbient := z.ambient
  toSettings := s.settings z.E L
  fits := {
    log_dg := show s.u.Mod (hlog z.k.dg) from by cases s; trop
    rd := show s.u.Mod z.k.rd from by cases s; trop [z.rd_mod]
    kit := show s.u.Mod (z.k.kitCost z.staff.kit) from by cases s; trop
    ram := fun p h => s.bad_mem z.E p (z.staff.ram _ h)
  }

set_option synthInstance.maxSize 4096

/-- Lane layout of the final archive. -/
abbrev lanes := z.Spect ×ᵢ (Active z.E ×ᵢ Pack z.E)

abbrev params := z.paramsAt .main z.lanes


theorem spect_card :
    1 ≤ (hcard z.Spect : ℝˢ) ∧ (hcard z.Spect : ℝˢ) ≤ Cloud 680000000 :=
  Ramp.card_limits_step _ _ (by unfold Ramp.info; trop [z.spect_mod])

instance : Testable z.Spect := by
  rw [testable_iff_card]; trop [z.spect_card]

example : Testable z.lanes := inferInstance

theorem lanes_card : (hcard z.lanes : ℝˢ) ≤ Cloud 640000000 := by
  rw [lanes,card_prod,card_prod]
  trop [z.spect_card, active_card z.E, pack_card z.E]

end Filing
end OAI.NumberTheory.RankCircuits
