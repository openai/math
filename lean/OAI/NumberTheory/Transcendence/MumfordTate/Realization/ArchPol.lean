module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.Groups.RSys.Readable
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-! # Polarizability and effectivity on archimedean realization -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open Groups MumfordTate

variable {K : IntermediateField ℚ ℂ} {k : Type} [Field k] {s : k →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {i : ℤ} {A : SchFT k} [Smooth A.π] [IsProjective A.π] {X : Cell (SchFT k)}

lemma arch_polarizable [ArchTateTheory] [HodgePolar]
    (r : (single A).Frames s i n) (hs : LandsIn s K) :
    (r.arch K).Polarizable weilParam ((archTate K).linePow (-i)) :=
  .of_reads ((HodgePolar.polarizes s).polarizable A i r.b) (r.reads_arch hs)
    ((reads_archTate hs).linePow _)

lemma arch_F_top [FrameMixed] [Geo.LogComparison]
    (r : X.Frames s i n) (K) {p : ℤ} (h : p ≤ 0) :
    (r.arch K).F id p = ⊤ := by
  rw [arch_F, F, F_eq_top _ _ _ h, Submodule.comap_top]

end OAI.NumberTheory.Transcendence.Cell.Frames
