module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Tape
public import OAI.NumberTheory.RankCircuits.LT.Arch.Rough
public import OAI.NumberTheory.RankCircuits.LT.Amp.GL

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

/-- A smoothing parabolic killer controls the spectral recording. -/
structure DeckReady (s : ℝ) (D : Amp G) : Prop where
  pos : 0 < s
  selfadj : star D = D
  kills : Kills s D
  smooth : D.Smooth
  level : Ade.leftLevel K D
  rough : ∀ v : Spot K none, D.Rough v.place.postG

/-- Optional knobs for simultaneous diagonalization. -/
structure PanelReady (D : Amp G) (S : Set (Amp G)) : Prop where
  compatible : ∀ A ∈ S, Commute A D
  commute : ∀ A ∈ S, ∀ B ∈ S, Commute A B
  stable : ∀ A ∈ S, star A ∈ S

/-- The kernel traces are recorded spectrally, after sufficiently high
powers of the parabolic killer. -/
class Playback : Prop where
  records {K : Type} [Field K] [NumberField K] {s : ℝ}
    {σ : GL2 (Ade K) → GL2 (Ade K)}
    {D : Amp (GL2 (Ade K))} {S : Set (Amp (GL2 (Ade K)))}
    (d : DeckReady s D) (p : PanelReady D S)
    (hσ : σ = id ∨ ∃ j : K →+* K, σ = GL2.map (Ade.map j)) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Tape s σ D S (2 * m))

export Playback (records)

end OAI.NumberTheory.RankCircuits.LT.Kernel
