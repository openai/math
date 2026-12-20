/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Manifest
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hawser
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.Freeze.Console

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Square Igneous Pas

variable (z : Archive)

/-- Ports for the transfer spectator. -/
abbrev Air := Pas.Air z.Spect pencilWidthN (Freeze.KeysPad z.E)

example (a : z.Air) : hpOrth a.tank a.home := a.orth_tank_wing ..

def hawser : Hawser z.main z.Spect := ⟨strandProduct z.k z.Spect _⟩

lemma cold_fueled {s : Slot}
    (h : z.main.Live s) : (z.hawser.cold s).Fueled :=
  z.hawser.cold_fueled (by trop) (by trop) h

end OAI.NumberTheory.RankCircuits.Archive

namespace OAI.NumberTheory.RankCircuits.Filing
open NSA Growth Square Igneous Pas

abbrev Air (z : Filing) := Pas.Air z.Spect pencilWidthN (Freeze.KeysPad z.E)

variable (E : EC.Env)

private lemma pad_mod : gS.Mod (hlog (hcard (Freeze.KeysPad E))) := by
  have e : hlog (hcard (Freeze.KeysPad E)) = std (E.r : ℝ) * (2 * hlog (master E)) := by
    standardize
    simp [Nat.card_eq_fintype_card, Freeze.Dot, EC.Grid.card, Real.log_pow]
  rw [e]
  trop


lemma exists_air [PlaceAPI] (hc : Calibrates) (he : PNT.Effective)
    (k : ℝˢ) (hk : 1 ≤ k ∧ k ≼ 1) :
    ∃ z : Filing, z.E = E ∧ z.K0 = k ∧ Nonempty z.Air := by
  let spec := Cabin pencilWidthN (Freeze.KeysPad E)
  have : Nonempty spec := cabin_nonempty (ScaleSeq.QN_pos _)
  let := HIdx.classical spec
  obtain ⟨st⟩ := staffed E hc
  let z : Filing := {
    E := E
    effective := he
    Spect := spec
    even := cabin_even ..
    spect_mod := cabin_mod (pad_mod E)
    staff := st
    K0 := k
    bound_K0 := hk }
  exact ⟨z,rfl,rfl,⟨cabinAir ..⟩⟩

end OAI.NumberTheory.RankCircuits.Filing
