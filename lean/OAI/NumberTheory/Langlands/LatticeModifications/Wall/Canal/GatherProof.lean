module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Distinguish
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Gather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh

/-!
# # Gathering probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

theorem gather (R : Roster)
    [CourtyardAPI R.k] [ChartedAPI R.k] [ScanAPI R] [ScreenAPI R]
    [ClearSky R] [∀ S : Shape R, Clamber S] : Gather R where
  lift := by
    intro S S' D ι _ dot O q v P s
    have low := ScanAPI.sp v
    obtain ⟨Z,z,spots,m,reads⟩ := Probe.spots_more P q.scan low
    have vz := ScanAPI.sp z
    use Z.level
    intro n le A G r p C f hoists
    choose test read using spots
    let c : Curtain C dot p P Z :=
      ⟨by exact_mod_cast le,test,read,fun i => (hoists i).some⟩
    have base (l : ℕ) := (S'.atlas_pqp l).charted
    have : FpqcSheaf (S'.atlas O.reed.level) := (base _).fpqcSheaf
    exact c.descend m low (c.distinguishes (base _) vz low s reads) reads (c.hang_fpqc vz f)
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
