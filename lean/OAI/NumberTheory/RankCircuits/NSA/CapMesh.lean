/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Scale

def capMesh (G : Scale) (t : MeshIndex) := meshWeight t * G.v

variable {G : Scale}

@[legal] theorem legal_capMesh : Legal G.capMesh := by unfold capMesh meshWeight; legal

theorem capMesh_nonneg (t : MeshIndex) : 0 ≤ G.capMesh t := by
  unfold capMesh; trop [meshWeight_bounds t]

theorem capMesh_mod (t : MeshIndex) : G.Mod (G.capMesh t) := by
  unfold capMesh; trop [meshWeight_bounds t]

theorem capMesh_res_surject {x : G.R} (hx : 0 ≤ x) (h : x ≤ G.res G.v) :
    ∃ t, G.res (G.capMesh t) = x := by
  obtain ⟨t,e⟩ := probeMesh_surject hx h
  refine ⟨t, ?_⟩
  unfold probeMesh probeDial res' at e
  unfold capMesh
  rw [res_mul (by trop only [meshWeight_bounds t]) (by trop only)]
  simpa only [zero_add, sub_zero] using e

end OAI.NumberTheory.RankCircuits.NSA.Scale
