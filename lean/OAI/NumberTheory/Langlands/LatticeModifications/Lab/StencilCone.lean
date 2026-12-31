module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The cone spanned by a finite stencil
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Set

variable {σ ι : Type} [Finite σ]

theorem orthant_pos {x} : (orthant σ).Pos x ↔ ∀ i, 0 < x i := .rfl

theorem orthant_tube {z} : z ∈ (orthant σ).tube ↔ ∀ i, 0 < (z i).im := .rfl

theorem orthant_nn {x} : (orthant σ).NN x ↔ ∀ i, 0 ≤ x i := by
  constructor
  · intro h i
    have c := isClosed_le (continuous_const (y := 0)) (continuous_apply i : Continuous
      (fun y : σ → ℝ => y i))
    exact closure_minimal (fun y hy => (orthant_pos.mp hy i).le) c h
  · intro h
    have t : Filter.Tendsto (fun r : ℝ => x + r • (orthant σ).unit) (nhdsWithin 0 (Ioi 0))
        (nhds x) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun r : ℝ => x + r • (orthant σ).unit) by fun_prop).tendsto 0
    exact mem_closure_of_tendsto t (eventually_mem_nhdsWithin.mono fun r hr i =>
      add_pos_of_nonneg_of_pos (h i) (mul_pos hr ((orthant σ).unit_pos i)))

theorem orthant_ctube {z} : z ∈ (orthant σ).ctube ↔ ∀ i, 0 ≤ (z i).im := orthant_nn

theorem orthant_le {x y} : (orthant σ).Le x y ↔ x ≤ y := by
  rw [le_iff, orthant_nn]
  exact forall_congr' fun _ => sub_nonneg

theorem orthant_axis (i : σ) : (orthant σ).NN (Euler.axis i) := by
  classical
  rw [orthant_nn, Euler.axis_eq_single]
  intro j
  rw [Pi.single_apply]
  split <;> norm_num

namespace Stencil

variable (s : Stencil σ ι)

@[simp] theorem mat_axis (i) : s.mat (Euler.axis i) = s.dir i := Euler.columns_axis ..

@[simp] theorem label_zero : s.label 0 = s.origin := by simp [label]

@[simp] theorem route_lin : s.route.lin = cx (rx s.mat) := rfl

@[simp] theorem route_vec : s.route.vec = rx s.mat := rfl

theorem route_apply (z) : s.route z = cx (rx s.mat) z - rc (qr s.origin) :=
  (sub_eq_add_neg ..).symm

@[simp] theorem route_zero : s.route 0 = -rc (qr s.origin) := by simp [route_apply]

@[simp] theorem route_label (x) : s.route (-rc (qr x)) = -rc (qr (s.label x)) := by
  simp [route_apply, label, sub_eq_add_neg]

@[simp] theorem im_route (z) : im (s.route z) = rx s.mat (im z) := by
  rw [s.route.im_run]
  simp

variable {s}

theorem Full.surj_label (h : s.Full) : Function.Surjective s.label := by
  intro y
  obtain ⟨x, hx⟩ := h (y - s.origin)
  exact ⟨x, by simp [label, hx]⟩

variable [Finite ι]

theorem Full.surj_rx (h : s.Full) : Function.Surjective (rx s.mat) := by
  obtain ⟨g, hg⟩ := s.mat.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  have e := Route.ofRat_comp s.mat g
  rw [hg, Route.ofRat_id] at e
  intro y
  exact ⟨rx g y, congrArg (fun p => p.vec y) e.symm⟩

theorem Full.surj_lin (h : s.Full) : Function.Surjective s.route.lin := by
  intro z
  obtain ⟨x, hx⟩ := h.surj_rx (re z)
  obtain ⟨y, hy⟩ := h.surj_rx (im z)
  refine ⟨rc x + ic y, ?_⟩
  rw [map_add, s.route.real, s.route.lin_ic, route_vec, hx, hy, rc_add_ic]

theorem Full.open_route (h : s.Full) : IsOpenMap s.route := by
  rw [show (s.route : _ → _) = (s.route 0 + ·) ∘ s.route.lin from funext s.route.formula]
  exact (isOpenMap_add_left _).comp (s.route.lin.isOpenMap_of_finiteDimensional h.surj_lin)

theorem Full.open_rx (h : s.Full) : IsOpenMap (rx s.mat) :=
  (rx s.mat).isOpenMap_of_finiteDimensional h.surj_rx

def coneOfFull (s : Stencil σ ι) (h : s.Full) : Lab ι where
  Pos y := ∃ x, (orthant σ).Pos x ∧ rx s.mat x = y
  add := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x+y, hx.add hy, map_add ..⟩
  smul := by
    rintro t _ ht ⟨x, hx, rfl⟩
    exact ⟨t • x, hx.smul ht, map_smul ..⟩
  exists_pos := ⟨_, _, (orthant σ).unit_pos, rfl⟩
  isOpen := h.open_rx _ (orthant σ).isOpen

open Classical in
/-- Open cone spanned by a stencil, defaulting to the orthant if not Full. -/
def cone (s : Stencil σ ι) : Lab ι :=
  if h : s.Full then s.coneOfFull h else orthant ι

theorem Full.pos (h : s.Full) {y} :
    s.cone.Pos y ↔ ∃ x, (orthant σ).Pos x ∧ rx s.mat x = y := by
  rw [cone, dite_eq_left h]; rfl

theorem Full.enters (h : s.Full) : s.route.Enters (orthant σ) s.cone := by
  apply Route.Enters.of_maps
  intro z hz
  rw [mem_tube, im_route, h.pos]
  exact ⟨_, hz, rfl⟩

theorem Full.covers (h : s.Full) : s.Covers s.cone := by
  intro z hz
  obtain ⟨y, hy, yi⟩ := h.pos.mp (mem_tube.mp hz)
  obtain ⟨x, xr⟩ := h.surj_rx (re z + qr s.origin)
  refine ⟨rc x + ic y, ?_, ?_⟩
  · rwa [mem_tube, map_add, im_rc, im_ic, zero_add]
  rw [Route.formula, map_add, s.route.real, s.route.lin_ic, route_vec, xr, yi,
    route_zero, map_add, add_comm (rc (re z)), add_assoc, rc_add_ic, neg_add_cancel_left]

theorem Full.covers_iff (h : s.Full) {L : Lab ι} : s.Covers L ↔ L.Pos ≤ s.cone.Pos := by
  constructor
  · intro g y hy
    have yz : ic y ∈ L.tube := by simpa only [mem_tube, im_ic]
    obtain ⟨z, hz, e⟩ := g yz
    simpa only [e, mem_tube, im_ic] using h.enters.maps hz
  · exact fun g z hz => h.covers (show z ∈ s.cone.tube from g _ hz)

end Stencil

theorem pos_of_nn_nhds {L : Lab ι} {x}
    (h : {y | L.NN y} ∈ nhds x) : L.Pos x := by
  have t : Filter.Tendsto (fun r : ℝ => x - r • L.unit) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => x - r • L.unit) by fun_prop).tendsto 0
  obtain ⟨r, hr, rp⟩ := ((t.eventually (p := L.NN) h).and eventually_mem_nhdsWithin).exists
  simpa using hr.add_pos (L.unit_pos.smul rp)

namespace Stencil

variable {s : Stencil σ ι} {L : Lab ι}

theorem safe_iff : s.route.Safe (orthant σ) L ↔ ∀ i, L.NN (qr (s.dir i)) := by
  constructor
  · intro h i
    simpa using h.nn (orthant_axis i)
  · intro h
    let := Fintype.ofFinite σ
    constructor
    · simpa [mem_ctube] using L.nn_zero
    intro x hx
    rw [route_vec, ← Euler.map_axis_expansion]
    exact NN.sum _ fun i _ => by
      rw [rx_axis, mat_axis]
      exact (h i).smul (orthant_nn.mp hx i)

theorem Full.mono_iff [Finite ι] (h : s.Full) :
    s.cone.Pos ≤ L.Pos ↔ ∀ i, L.NN (qr (s.dir i)) := by
  rw [← safe_iff]
  constructor
  · intro g
    exact Route.Safe.of_maps fun _ hz => Pos.nn (g _ (h.enters.maps hz))
  · intro g x hx
    apply pos_of_nn_nhds
    refine Filter.mem_of_superset hx.mem ?_
    intro y hy
    obtain ⟨v, hv, rfl⟩ := h.pos.mp hy
    simpa using g.nn hv.nn

theorem Full.enters_of_dir [Finite ι] (h : s.Full) (g : ∀ i, L.NN (qr (s.dir i))) :
    s.route.Enters (orthant σ) L :=
  .of_maps fun _ hz => h.mono_iff.mpr g _ (h.enters.maps hz)

end Stencil
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
