module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FrameEnum
public import OAI.NumberTheory.Transcendence.Eff.Algebraic

/-! # Generator input -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

namespace FramesEff

variable [BettiBasisAPI]

theorem write : Can (
    EFIELD K, ECELL K A, ALL s : K →+* ℂ,
      (INPUT x, exactC (s x)) ⟶ₑ INPUT i, EFIN n,
        INPUT f : A.Frames s i n, frameData f) := by
  eff_intro' K A s i n f
  eff_split
  · eff_apply BettiBasisAPI.write <;> eff
  · eff

theorem read [EDR] : Can (
    EFIELD K, ECELL K A, ALL s : K →+* ℂ,
      (INPUT x, exactC (s x)) ⟶ₑ INPUT i, EFIN n,
        ALL f : A.Frames s i n, frameData f ⟶ₑ getE f) := by
  eff_intro' K A s i n f +h
  eff_have : embedsEff K
  · eff_use s
    eff
  eff_split
  · eff_apply BettiBasisAPI.read
    all_goals first | eff_apply h eff_fst eff_stop | eff
  · eff_apply Vector.basis_of_coe
    all_goals first | eff_apply h eff_snd eff_stop | eff

end FramesEff

theorem GeneratorInput.assemblyStep [CellEnum] [GQOrbit] [BettiBasisAPI] [FrameEnum]
    [EDR] [Cell.Frames.Existence] : GeneratorInput where
  numberField K _ := can_nfData K
  rat := by
    eff_split
    · eff
    eff_intro x
    have e : (algebraMap ℚ ℂ) x = ((x : qbar) : ℂ) := by simp
    rw [e]; eff
  base := by eff
  cell s h A := by
    obtain ⟨A,rfl⟩ := SCell.surj A
    exact ⟨inferInstance, Can.of_enumerate (by eff_apply CellEnum.cells; eff) A⟩
  frames {k} _ _ s h A _ hA i n _ _ hn f := by
    have he : Can (embedsEff k) := by eff_use s; eff
    have hi : Eff i := Can.of_enumerate (by eff) i
    have hf : Eff f := Can.of_enumerate (by eff) f
    eff_apply FramesEff.write
    all_goals eff
  construct := by
    eff_intro' k s A i
    eff_have : embedsEff k
    · eff_use s; eff
    have hex : Nonempty (Σ n : ℕ, A.Frames s i (Fin n)) := by
      obtain ⟨n,⟨f⟩⟩ := A.exists_frames s i
      exact ⟨⟨n,f⟩⟩
    eff_obtain p := can_element _ hex
    · eff
    eff_use p.1
    eff_use p.2
    eff_split
    · eff
    eff_apply FramesEff.write
    all_goals eff
  extend := by
    eff_intro' k s A i n b
    eff_have : embedsEff k
    · eff_use s; eff
    eff_have : getE b
    · eff_apply BettiBasisAPI.read <;> eff
    eff_obtain f hf := FramesEff.extend k A s i n b
    · eff
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use f
    eff_split
    · eff_apply FramesEff.write <;> eff
    · exact hf

end OAI.NumberTheory.Transcendence.Effective
