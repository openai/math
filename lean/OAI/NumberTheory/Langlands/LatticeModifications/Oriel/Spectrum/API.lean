module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI

/-!
# Horizontal arrow evaluations: all ranks

The same positive reading criterion, even on arbitrary packets, not just
those of rank one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


class Spectrum : Prop where
  sees [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T}
      {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records} {b s}
      (hb : t.Backed U F a m b s)
      {c z w y B} {f : B ⟶ ((x.scene U F m).gen c).obj w}
      (hf : Wh t U F a m c z w y f)
      {Y : Mint (bare x U F m).studio.heart} {r : ℝ} (yes : Y.Good r)
      (S : (bare x U F m).studio.Sightline F.cone c Y)
      (p : (bare x U F m).test.Packet) :
    RecordsAt t U F a m c w y f Y S p

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
