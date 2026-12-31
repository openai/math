module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MonoView
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile

/-! # Paid mono-view -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

structure Monocle extends MonoView (m.station U F) (XP.head F a) (t.office F a m)
    (t.bill U F a m).reader where
  whole {q} (v : Valuable (m.station U F) (XP.head F a) q) :
    q.tag.yaw = 0 → (ι v).IsIso

class MonocleAPI : Prop where
  get [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
      {t : Narrow x} {U F a m b s} (hb : t.Backed U F a m b s) :
    Nonempty (Monocle t U F a m)

variable {t U F a m} (v : Monocle t U F a m)

abbrev Monocle.mint (Y : Mint (bare x U F m).studio.heart) :
    Mint (t.bill U F a m).studio.heart :=
  Y.pull v.see

lemma Monocle.good {Y : Mint (bare x U F m).studio.heart} {r : ℝ} (h : Y.Good r) :
    (v.mint Y).Good r :=
  h.pull_one v.scales

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
