module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Inside prices over horizontal ones
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open Lab Wall Filter Topology

variable {σ : Type} [Finite σ]
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    (h : Q.Healthy)

include h

lemma width_old (z) : Q.width (Q.dir.old z) = z := by
  have a : im (Q.width (Q.dir.old z)) = im z := by
    change Q.width (im (Q.dir.old z)) = _
    rw [Route.im_run, h.valid.zero, map_zero, zero_add, Q.dir_old_vec, Q.width_hor]
  have b : re (Q.width (Q.dir.old z)) = re z := by
    change Q.width (re (Q.dir.old z)) = _
    rw [Route.re_run, h.valid.zero, map_zero, zero_add, Q.dir_old_vec, Q.width_hor]
  exact funext fun i => Complex.ext (congrFun b i) (congrFun a i)

lemma interior_width {z} (hz : z ∈ Q.cone.tube) : Q.width z ∈ (orthant σ).tube :=
  (h.pos.mp hz).1

lemma interior_lift {w} (hw : w ∈ (orthant σ).tube) :
    ∃ z ∈ Q.cone.tube, Q.width z = w := by
  let L := orthant σ
  let a := Q.cone.base
  let n := Q.width a
  have t : Tendsto (fun r : ℝ => w - r • n) (𝓝[>] 0) (𝓝 w) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => w - r • n) by fun_prop).tendsto 0
  obtain ⟨r,hr,g⟩ := (eventually_mem_nhdsWithin.and
    (t.eventually (L.open_tube.mem_nhds hw))).exists
  refine ⟨r • a + Q.dir.old (w-r • n), add_mem_tube ?_
    (h.valid.safe.maps_closed (L.tube_subset_ctube g)), ?_⟩
  · rw [mem_tube,map_smul]
    exact Pos.smul Q.cone.base_mem hr
  · rw [map_add,width_old h]
    change r • n + (w - r • n) = _
    abel

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
