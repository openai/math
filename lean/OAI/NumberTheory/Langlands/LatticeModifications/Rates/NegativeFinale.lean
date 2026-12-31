module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Fat
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Loud
import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Antiphon
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Armed
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CinderProof
import OAI.NumberTheory.Langlands.LatticeModifications.WarpProof
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Roof

/-! Negative-separation arguments together. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope MGL EN Compression _root_.Filter ArithmeticIntersections.Meters

variable [HaveLocale] [HaveTrajectory]

omit [HaveLocale] [HaveTrajectory] in
private theorem ids [ShellBaseAPI] : Identities where
  period E T he h := by
    refine ⟨E.vol_pos, ?_, E.rate_log he⟩
    rw [Traj.Env.dest, Period.mark_J0 E.Λ h]
    exact ShellBaseAPI.vol_pos _
  norm hw _ _ q := by rw [coolDir_speed_sq, hw.rate]

public theorem negativeAPI_cond
    [SpliceAPI] [ThermalNaturalAPI] [Digit.ShellAPI] [PlayedAPI] [ShellAPI] [FatAPI]
    [ShellBaseAPI] [ThermalAPI] [DetectorAPI] [RealAPI] [ReadAPI]
    [∀ p : Nat.Primes, Fr.API p.val] :
    NegativeAPI := by
  let := antiphonAPI ids
  have sharp := warpSharpAPI_of_extract fun h _ ht => ReadAPI.extract_ok h.good ht
  let := sharp.warpAPI
  refine ⟨inferInstance, sharp, ?_⟩
  intro F _ _ S t
  obtain ⟨L, sound⟩ := exists_sound S t
  have arm {p} (l : S.Scope p) := armedLaw l l.exhaust
  have snow {p} (l : S.Scope p) :=
    snowLaw sound sound.bandContact (arm l) l.detection
  exact ⟨sound.bandContact, arm, snow, fun l => (snow l).frostLaw,
    fun l => cinderLaw sound (arm l)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
