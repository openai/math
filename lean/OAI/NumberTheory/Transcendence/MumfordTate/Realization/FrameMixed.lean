module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

/-! # Cell cohomology in frames carries a mixed Hodge structure -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Groups

namespace Cell.Frames

variable {k : Type} [Field k] {s : k →+* ℂ} {X : Cell (SchFT k)} {i : ℤ}
  {n : Type} [Fintype n] (r : X.Frames s i n)

lemma barB_B (v) : X.barB s i (r.B v) = r.B (star v) := by
  simp only [B_apply, map_sum, map_smulₛₗ, bc, barB_castB]; rfl

lemma conjSub_F (p) : conjSub (r.F p) = (X.barF s i p).comap r.B := by
  ext v
  rw [mem_conjSub, mem_F, Submodule.mem_comap, mem_barF, barB_B]

end Cell.Frames

open Cell

theorem MumfordTate.FrameMixed.assemblyStep [Geo.Mixed] : FrameMixed where
  mixed {_ _ X s i _ _} r := by
    constructor
    · intro w
      rw [Frames.W, ← spanMap_W_rat]
      exact (isBC_vecMap _).spanMap_comap (X.isBC_coeffRat ℂ s i)
        (fun v => r.B_vecMap v) (X.W s ℚ i w)
    · simp_rw [Frames.conjSub_F]
      exact (X.isOpposed s i).comap_bijective r.bijective_B

end OAI.NumberTheory.Transcendence
