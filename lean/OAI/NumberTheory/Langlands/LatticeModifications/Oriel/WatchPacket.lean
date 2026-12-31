module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Witness
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Track

/-! # Reading at arbitrary rank-one packets -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}

variable [Service] [CanvasLaw] [CastLaw] [PackLaw] [IrisAPI] [OpenWater]

theorem watch_packet
    (k : Stereoscope t U F a m d) (reach : Function.Surjective k.s.label)
    (v : Monocle t U F a m)
    (groove : (bare x U F m).test.Grooved)
    {b s} (hb : t.Backed U F a m b s)
    (hf : Wh t U F a m c z w y f)
    {r : ℝ} (good : Y.Good r)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    {p : (bare x U F m).test.Packet} (one : (bare x U F m).test.rank p = 1) :
    Watches v S p f y := by
  obtain ⟨u,hu⟩ := reach ((bare x U F m).test.label p)
  have e := groove (k.point (bundle d u)) p
    ((k.cal.pencil.label u).trans hu) (k.cal.pencil.rank u) one
  exact (watches_track v S good hb e).mp (k.watch_here' v S hb hf good _)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
