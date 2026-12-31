module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Window
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! Window by fixed nominal comparison. Cf. Window.of_span. -/

public section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Lab Filter Topology

section
variable {I ι κ : Type} {L : Lab ι} {M : Lab κ} [Finite κ] {p : Route ι κ}

theorem silent_admits {V : Venue M} {d} (b : V.P.Bench d) (hp : p.Safe L M)
    {x y} (hy : M.Pos y) (s : V.P.Silent (y - p.vec x)) :
    V.P.Admits L p := by
  -- As in Nominal.admits
  refine (Chart.Quiet.ic_of_silent s).admits b hp (y := ic x) ?_
  rw [mem_tube,map_add,p.im_run,im_ic,im_ic,add_assoc,add_sub_cancel]
  exact NN.add_pos hp.zero hy

theorem silent_window {U : UFrame I} {A : I → Venue M} (hp : p.Safe L M)
    {x y} (hy : M.Pos y) (s : ∀ᶠ i in U.f, (A i).P.Silent (y - p.vec x)) :
    Window U A L p := by
  have t : Tendsto (fun r : ℝ => L.base - r • ic x) (𝓝 0) (𝓝 L.base) := by
    simpa using (show Continuous (fun r : ℝ => L.base - r • ic x) by fun_prop).tendsto 0
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from eventually_mem_nhdsWithin).and
    ((t.mono_left nhdsWithin_le_nhds).eventually (L.open_tube.mem_nhds L.base_mem))).exists
  change L.base - r • ic x ∈ L.tube at h
  refine ⟨_, _, tendsto_const_nhds, s.mono (fun _ w =>
    (Chart.Quiet.ic_of_silent w).real_smul r), ?_⟩
  have k := hp.maps_closed (L.tube_subset_ctube h)
  rw [mem_ctube,p.im_run,map_sub,map_smul,im_ic,map_sub,map_smul] at k
  rw [mem_tube,map_add,p.im_run,map_smul,im_ic]
  apply Eq.mp _ (k.add_pos (hy.smul hr))
  exact congrArg M.Pos (by rw [smul_sub]; abel)

end

theorem nominal_window {I ι κ ν : Type} {U : UFrame I} {L : Lab ι} {M : Lab κ}
    [Finite κ] {A : I → Venue M} {p : Route ι κ} (hp : p.Safe L M)
    {f : (κ → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (n : ∀ᶠ i in U.f, (A i).P.Nominal f)
    {x y} (hy : M.Pos y) (e : f (p.vec x) = f y) :
    Window U A L p := by
  apply silent_window hp (x := x) hy
  exact n.mono (fun _ w => w (by simp [e]))

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
