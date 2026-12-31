module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Routes between label cones and their calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Set Filter Topology

namespace Route

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν}

theorem formula (p : Route ι κ) (z) : p z = p 0 + p.lin z := by simpa using p.move 0 z

theorem lin_ic (p : Route ι κ) (x) : p.lin (ic x) = ic (p.vec x) := by
  simp [ic, p.real]

theorem lin_formula (p : Route ι κ) (z) :
    p.lin z = rc (p.vec (re z)) + ic (p.vec (im z)) := by
  rw [← p.real, ← p.lin_ic, ← map_add, rc_add_ic]

theorem re_lin (p : Route ι κ) (z) : re (p.lin z) = p.vec (re z) := by
  rw [p.lin_formula]
  simp

theorem im_lin (p : Route ι κ) (z) : im (p.lin z) = p.vec (im z) := by
  rw [p.lin_formula]
  simp

theorem re_run (p : Route ι κ) (z) : re (p z) = re (p 0) + p.vec (re z) := by
  rw [formula p z, map_add, p.re_lin]

theorem im_run (p : Route ι κ) (z) : im (p z) = im (p 0) + p.vec (im z) := by
  rw [formula p z, map_add, p.im_lin]

theorem lin_sub (p : Route ι κ) (z w) : p.lin (z - w) = p z - p w := by
  rw [formula p z, formula p w, map_sub, add_sub_add_left_eq_sub]

@[ext] theorem ext {p q : Route ι κ} (h : ∀ z, p z = q z) : p = q := by
  have l (z) : p.lin z = q.lin z := by
    have e := p.lin_sub z 0
    rwa [h, h, ← q.lin_sub, sub_zero] at e
  have v (x) : p.vec x = q.vec x := by simpa [re_lin] using congrArg re (l (rc x))
  have lr := LinearMap.ext l
  have vr := LinearMap.ext v
  have hr := funext h
  cases p
  cases q
  congr

theorem ext_vec {p q : Route ι κ} (h : p 0 = q 0) (v : ∀ x, p.vec x = q.vec x) : p = q :=
  ext fun z => by rw [formula p z, formula q z, h, p.lin_formula, q.lin_formula, v, v]

@[fun_prop] theorem continuous_lin [Finite ι] (p : Route ι κ) : Continuous p.lin := by
  let := Fintype.ofFinite ι
  exact p.lin.continuous_of_finiteDimensional

@[fun_prop] theorem continuous_vec [Finite ι] (p : Route ι κ) : Continuous p.vec := by
  let := Fintype.ofFinite ι
  exact p.vec.continuous_of_finiteDimensional

@[fun_prop] theorem continuous [Finite ι] (p : Route ι κ) : Continuous p := by
  rw [funext (formula p)]
  exact continuous_const.add p.continuous_lin

@[simp] theorem id_apply (x) : (id ι) x = x := rfl

@[simp] theorem id_vec (x) : (id ι).vec x = x := rfl

@[simp] theorem id_lin (x) : (id ι).lin x = x := rfl

@[simp] theorem comp_apply (q : Route κ ν) (p : Route ι κ) (x) : (q.comp p) x = q (p x) := rfl

@[simp] theorem comp_vec (q : Route κ ν) (p : Route ι κ) (x) :
    (q.comp p).vec x = q.vec (p.vec x) := rfl

@[simp] theorem comp_lin (q : Route κ ν) (p : Route ι κ) (x) :
    (q.comp p).lin x = q.lin (p.lin x) := rfl

@[simp] theorem shift_apply (a : ι → ℂ) (x) : (shift a) x = x + a := rfl

@[simp] theorem shift_vec (a : ι → ℂ) (x) : (shift a).vec x = x := rfl

@[simp] theorem shift_lin (a : ι → ℂ) (x) : (shift a).lin x = x := rfl

@[simp] theorem const_apply (ι : Type) (a : κ → ℂ) (x) : (const ι a) x = a := rfl

@[simp] theorem const_vec (ι : Type) (a : κ → ℂ) (x) : (const ι a).vec x = 0 := rfl

@[simp] theorem const_lin (ι : Type) (a : κ → ℂ) (x) : (const ι a).lin x = 0 := rfl

@[simp] theorem id_comp (p : Route ι κ) : (id κ).comp p = p := rfl

@[simp] theorem comp_id (p : Route ι κ) : p.comp (id ι) = p := rfl

theorem comp_assoc {δ : Type} (r : Route ν δ) (q : Route κ ν) (p : Route ι κ) :
    (r.comp q).comp p = r.comp (q.comp p) := rfl

@[simp] theorem shift_zero : shift 0 = id ι := ext fun _ => add_zero _

theorem comp_shift (p : Route ι κ) (a) :
    p.comp (shift a) = (shift (p.lin a)).comp p :=
  ext fun z => p.move z a

variable {p : Route ι κ} {q : Route κ ν}

namespace Safe

theorem lin_nn (h : p.Safe L M) {z} (hz : z ∈ L.ctube) : p.lin z ∈ M.ctube := by
  rw [mem_ctube, im_lin]; exact h.nn hz

theorem maps_closed (h : p.Safe L M) : MapsTo p L.ctube M.ctube := by
  intro z hz
  rw [formula p z]; exact add_mem_ctube h.zero (h.lin_nn hz)

theorem comp (g : q.Safe M N) (h : p.Safe L M) : (q.comp p).Safe L N :=
  ⟨g.maps_closed h.zero, fun hx => g.nn (h.nn hx)⟩

theorem le (h : p.Safe L M) {x y} (a : L.Le x y) : M.Le (p.vec x) (p.vec y) := by
  rw [le_iff, ← map_sub]; exact h.nn a

theorem fits (h : p.Safe L M) {x y} (a : L.Fits x y) : M.Fits (p.vec x) (p.vec y) :=
  ⟨h.le a.le, by rw [← map_neg]; exact h.le a.neg_le⟩

theorem fitsC (h : p.Safe L M) {z y} (a : L.FitsC z y) : M.FitsC (p.lin z) (p.vec y) := by
  rw [FitsC, re_lin, im_lin]
  exact ⟨h.fits a.real, h.fits a.imag⟩

theorem le_im (h : p.Safe L M) (z) : M.Le (p.vec (im z)) (im (p z)) := by
  rw [le_iff, im_run, add_sub_cancel_right]
  exact h.zero

theorem fitsC_im (h : p.Safe L M) {z w t} (a : L.FitsC w (t • im z)) (ht : (0 : ℝ) ≤ t) :
    M.FitsC (p.lin w) (t • im (p z)) := by
  apply (h.fitsC a).mono
  rw [map_smul]; exact (h.le_im z).smul ht

theorem enters (h : p.Safe L M) {z} (hz : p z ∈ M.tube) : p.Enters L M := by
  refine ⟨h, fun w hw => ?_⟩
  obtain ⟨k, hk, f⟩ := Pos.exists_fits hw (im z)
  have hk1 : 0 < k + 1 := add_pos hk one_pos
  have e : M.Le (im (p z)) ((k + 1) • im (p w)) := by
    rw [im_run p z, im_run p w, smul_add]
    refine Le.add ?_ ?_
    · simpa using NN.le_smul h.zero (show 1 ≤ k + 1 by linarith)
    · rw [← map_smul]
      exact h.le (f.le.trans ((Pos.nn hw).le_smul (by linarith)))
  have a := (Pos.mono hz e).smul (inv_pos.mpr hk1)
  rwa [inv_smul_smul₀ hk1.ne'] at a

theorem of_closed (g : MapsTo p L.ctube M.ctube) : p.Safe L M := by
  refine ⟨g L.zero_mem_ctube, fun {x} hx => ?_⟩
  have t : Tendsto (fun r : ℝ => r • im (p 0) + p.vec x) (𝓝[>] 0) (𝓝 (p.vec x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => r • im (p 0) + p.vec x) by fun_prop).tendsto 0
  apply M.closed_nn.mem_of_tendsto t
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  have a : ic (r⁻¹ • x) ∈ L.ctube := by
    rw [mem_ctube, im_ic]; exact hx.smul (by positivity)
  have b := (mem_ctube.mp (g a)).smul rp.le
  rwa [im_run, im_ic, smul_add, map_smul, smul_inv_smul₀ rp.ne'] at b

theorem of_maps (g : MapsTo p L.tube M.ctube) : p.Safe L M := by
  apply of_closed
  intro z hz
  have t : Tendsto (fun r : ℝ => p (z + r • L.base)) (𝓝[>] 0) (𝓝 (p z)) := by
    simp_rw [move, p.lin.map_smul_of_tower]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => p z + r • p.lin L.base) by fun_prop).tendsto 0
  exact M.closed_ctube.mem_of_tendsto t
    (((tendsto_nhdsWithin_iff.mp (tendsto_lift hz L.base_mem)).2).mono fun _ h => g h)

end Safe

theorem Enters.comp (g : q.Enters M N) (h : p.Enters L M) : (q.comp p).Enters L N :=
  ⟨g.toSafe.comp h.toSafe, fun _ hz => g.maps (h.maps hz)⟩

theorem Enters.of_maps (g : MapsTo p L.tube M.tube) : p.Enters L M :=
  ⟨Safe.of_maps (fun _ hz => M.tube_subset_ctube (g hz)), g⟩

theorem enters_id (L : Lab ι) : (id ι).Enters L L := .of_maps fun _ h => h

theorem enters_shift {a} (ha : a ∈ L.ctube) : (shift a).Enters L L :=
  .of_maps fun _ hz => add_mem_tube hz ha

theorem safe_const (L : Lab ι) {b} (hb : b ∈ M.ctube) : (const ι b).Safe L M :=
  .of_maps fun _ _ => hb

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
