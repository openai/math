module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pre
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Natural

/-!
# Naturality of the sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


section

variable {B : Base} [B.R.NeutralTensor]
variable {L : ℝ} {t : Tape B.P L}
variable (r : Spring B t)

theorem Spring.nat (Z) {A A' : B.R.N} {Y : NC A} (h : Member B.D A Y)
    (p : Pad (B.R.ofN A) (B.R.ofN A')) :
    r.send Z (p.pad Y : NC A') = (p.extend (slot t Z)).pad (r.send Z Y) := by
  rw [p.formula, Pad.formula, Pad.extend_iso]
  have n := r.slots.natural Z.1 Z.2
  have c := r.core h
  have hp : p.carrier.Neutral := p.Z.2
  have hi : (p.carrier.tensor (B.R.ofN A)).Integral (B.R.ofN A') p.iso.hom :=
    ⟨p.e.hom, rfl⟩
  refine (n.push (r.action.core_tLeft c hp) A'.2 hi).trans ?_
  rw [n.spectator c hp]
  rw [IsoA.pull_eq_push]
  exact (Mor.seq_push _ _ _).symm

end

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {L : ℝ} {t : Tape B.P L} (r : Spring B t)

theorem pre_nat (n : ℕ) (Z) {A A' : B.R.N} {Y : NC A} (h : Member D A Y)
    (p : Pad (B.R.ofN A) (B.R.ofN A')) :
    (pre s r n).jet Z (p.pad Y : NC A') =
      (p.out t C Z).pad ((pre s r n).jet Z Y) := by
  simp only [pre]
  rw [← s.pad_corr p n h]
  exact r.nat (A' := A' ⊗ₒ C) Z (s.scalar n h) (p.extend (B.R.ofN C))

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
