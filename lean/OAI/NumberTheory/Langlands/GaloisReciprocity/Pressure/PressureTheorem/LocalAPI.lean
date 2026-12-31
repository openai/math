module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation.Schedule
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking

/-!
# Pressure theorem interface

Assume a regular full base, spinning tapes and motions, physical entropy selected
in a lift at rate 1, and joint Jensen along the motion/physical paths
as in P1. Then valid marked modulations admit the requested pressure
bound for their raw thermal panels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open ArithmeticIntersections Arith Probe LinearAlgebra.Langlands.MatrixTape

class PressureTheorem [Annuli.Pricer] : Prop where
  bound [HaveSun] {B : Base} [B.Regular] [B.R.Full] {T : PlaceTower}
    {s : Mixed.Spindle B.R} {d : Mixed.Flow B s}
    {N : Sky finiteKit B.R} {G : GLift N}
    {M : Sky.Screen B N (Meters.Physical.script T)}
    (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T)
    (hg : G.Good) (hm : M.Valid Set.univ Meters.Physical.rate 1)
    (hj : Marking.Joint (d.marking T ⊔ M.mark G Meters.Physical.stencil))
    {S : OpenSubgroup (AbsGal ℚ)} {ℓ : ℕ} [Fact ℓ.Prime] {m : Modulation S}
    {ι : Type} [Fintype ι] {dims : ι → ℕ} {L : Type}
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {mark : S → Marker (Shape dims) L} {k : ℕ} {sharp : Bool}
    (valid : m.Good ℓ) (h : Probe.Marking.Valid mark m ℓ k sharp)
    {ε : ℝ} (he : 0 < ε) :
    Bound m (m.schedule ℓ k sharp ε) (panelCosts B s (raw G mark))


end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
