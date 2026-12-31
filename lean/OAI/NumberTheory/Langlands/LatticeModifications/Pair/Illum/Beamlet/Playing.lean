module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens.Iris

/-! # Probe line grids on passive wires -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

open _root_.CategoryTheory Probe
variable {g : Focus O} {d : ℕ}


namespace Beamlet

variable [CanvasLaw]
variable {a d' pad} {p : Plate d' pad} (t : Beamlet O d')
variable (r : Lens g) (u : t.SafeOn a p)

/-- Agreement of chosen panels and probe evaluations, including edge maps. -/
lemma agrees (ex : TriCat.Exact (g.screen t.pencil)) :
    (t.band r u).raster.Agrees (p.draw ex g.gauge.Y.H0) :=
  ⟨fun x => g.glass t.pencil (pt (p.grade x)),
    fun q k j i X => g.glass_ray t.pencil (p.cross q k j i) X⟩

lemma fits [Stock.StepLaw] (v : Clear g d) (h : g.Films) (w : f.W.Inert)
    {P} (y : t.Eligible p P) : (t.band r u).Fits p.budget P := by
  obtain ⟨b,pos,j,hz,near⟩ := y
  have up : pt (Plate.z b) ∈ Probe.upper := by
    intro i
    change 0 < (Plate.z b).im
    rw [Plate.z_im]
    exact_mod_cast pos
  exact ⟨r.prints h w t u,
    j.projects g.ready.tails.zeroth (g.lights t.pencil v up hz) near (t.agrees r u _)⟩

end Beamlet

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
