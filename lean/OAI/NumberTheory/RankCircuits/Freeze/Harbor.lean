module

public import OAI.NumberTheory.RankCircuits.Freeze.Port
public import OAI.NumberTheory.RankCircuits.Marker.Live
public import OAI.NumberTheory.RankCircuits.Marker.Dilation
public import OAI.NumberTheory.RankCircuits.SPD.Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop


variable (E : Env) (k : ℕˢ)

private theorem retire (hk : RetireOK k) : k ≤ retireMax := by
  unfold RetireOK at hk
  rw [← QN_cast] at hk
  standardize with hk; exact_mod_cast hk

theorem zone_pool (hk : RetireOK k) (j : Marker) (hj : j ∈ zone E k) : j ∈ pool k :=
  (mem_pool ..).mpr (zone_live E k (retire _ hk) _ hj)

theorem last_wick (hk : RetireOK k) : last E k = wick k := by
  have e := last_spec E k (retire _ hk); have d := hval_wick k
  standardize with e d
  exact Fin.ext (by omega)

theorem flipG_entry {I : Obj} [HIdx I] (g : HGL I ℝ) (i j : I) :
    hm (flipG g) i j = hm g j i := by standardize; rw [val_star]; rfl

theorem fixedOff_hoist (g : Pilot E) : FixedOff (zone E k) (hoist E k g) := by
  intro i j h
  rcases h with hi | hj
  · rw [hoist_out E k _ hi,hm_one]
  · rw [← flipG_entry, ← hoist_star, hoist_out E k _ hj]
    standardize; simp [one_apply,eq_comm]

theorem fixedOff_pool (hk : RetireOK k) (g : Pilot E) : FixedOff (pool k) (hoist E k g) :=
  (fixedOff_hoist E k g).mono (zone_pool E k hk)

theorem turn_iff_flip {I : Obj} [HIdx I] (g : HGL I ℝ) : Turn g ↔ flipG g = g⁻¹ := by
  standardize; rw [← val_star]; exact Units.ext_iff.symm

theorem turn_hoist {g : Pilot E} (h : Turn g) : Turn (hoist E k g) := by
  rw [turn_iff_flip, ← hoist_star, (turn_iff_flip g).mp h, hoist_inv]

theorem dil_eq_eLine {I : Obj} [HIdx I] (x : I ⟶ᵢ ℝˢ) :
    dil x = eLine ((1/2 : ℝˢ) • x) := by
  standardize
  congr 2; ext; simp; ring

theorem hoist_dil (x : Lights E) :
    hoist E k (dil x) = dil (balance E k x) := by
  rw [dil_eq_eLine,dil_eq_eLine,hoist_eLine,balance_smul]

theorem balance_total (x : Lights E) : htotal (balance E k x) = 0 := by
  have h := balance_sum E k x
  standardize with h; exact h

abbrev Harbor := fixed (SPD (Port E))

@[internal] def arrive (g : Pilot E) : Harbor E :=
  ★((1 : SPD (Port E)).pull (star g))

@[internal] def inlet (g : Pilot E) (x : Lights E) : Harbor E :=
  ★(SPD.flat (star g) x)

@[internal] def cross (x y : Harbor E) (t : ℝˢ) : Harbor E := ★(x.chord y t)

theorem arrive_dil (g : Pilot E) (x : Lights E) :
    arrive E (g*dil x) = inlet E g x := by
  rw [dil_eq_eLine]
  standardize; norm_cast
  rw [star_mul,star_gl, ← flat_zero,flat_shift,add_zero]

theorem inlet_zero (g : Pilot E) : inlet E g 0 = arrive E g := by
  standardize; rw [flat_zero]

theorem exists_pair (x y : Harbor E) :
    ∃ g d, x = arrive E g ∧ y = arrive E (g*dil d) := by
  simp_rw [arrive_dil, ← inlet_zero]
  standardize
  obtain ⟨b,d,h⟩ := exists_flat_zero x y
  exact ⟨star b,d, by simpa⟩

theorem arrive_turn {g f : Pilot E} (h : arrive E g = arrive E f) : Turn (g⁻¹ * f) := by
  rw [turn_iff_flip]
  standardize with h
  apply_fun SPD.gl at h
  simp only [gl_pull,star_star,gl_one,mul_one] at h
  rw [star_mul,star_inv,_root_.mul_inv_rev,inv_inv]
  rw [← mul_right_cancel_iff (a := star g), inv_mul_cancel_right,
    mul_assoc,h, inv_mul_cancel_left]

theorem arrive_dist (g : Pilot E) (d : Lights E) :
    hdist (arrive E g) (arrive E (g*dil d)) = hvnorm d := by
  rw [arrive_dil, ← inlet_zero]
  apply (sq_eq_sq₀ (hdist_nonneg ..) (hvnorm_nonneg _)).mp
  rw [hvnorm_sq]
  standardize; rw [dist_sq,dsq_flat]; simp [dotProduct,sq]

theorem arrive_cross (g : Pilot E) (d : Lights E) (t : ℝˢ) :
    cross E (arrive E g) (arrive E (g*dil d)) t = arrive E (g*dil (t • d)) := by
  rw [arrive_dil,arrive_dil, ← inlet_zero]
  standardize; rw [chord_flat,smul_zero,zero_add]

open scoped Matrix.Norms.Frobenius in
theorem fair_of_ns {g : Pilot E} (h : NS (arrive E g)) : Fair E g := by
  have f : NS (hfrob (hm g)^2) :=
    h.map' (fun x => x.mat.trace) (by fun_prop) (by
      standardize
      beta_reduce
      rw [frob_sq_trace,mat_pull,mat_one,Matrix.mul_one,val_star,transpose_transpose])
  have v : NS (hfrob (hm g⁻¹)^2) :=
    h.map' (fun x => x.gl⁻¹.val.trace) (by
      have k : Continuous fun x : GL (Port E) ℝ => x⁻¹.val.trace := by fun_prop
      exact k.comp SPD.continuous_gl) (by
      standardize
      beta_reduce
      rw [frob_sq_trace,gl_pull,star_star,gl_one,mul_one,_root_.mul_inv_rev,
        ← star_inv,Units.val_mul,val_star,trace_mul_comm])
  obtain ⟨R,b⟩ := (grow_iff_std _).mp (show hfrob (hm g) + hfrob (hm g⁻¹) ≼ 1 by
    trop [f.bounded,v.bounded])
  apply ns_of_compact (compact_frame_box R)
  standardize with b
  exact ⟨(le_add_of_nonneg_right (norm_nonneg g⁻¹.val)).trans (le_trans (le_abs_self _) b),
    (le_add_of_nonneg_left (norm_nonneg g.val)).trans (le_trans (le_abs_self _) b)⟩

/-- A choice of pilot for each positive definite matrix. -/
@[internal] def scout (x : Harbor E) : Pilot E := ★(star x.exists_pull_one.choose)

theorem scout_spec (x : Harbor E) : arrive E (scout E x) = x := by
  standardize; rw [star_star]
  exact x.exists_pull_one.choose_spec.symm

theorem scout_fair {x : Harbor E} (h : NS x) : Fair E (scout E x) :=
  fair_of_ns _ (by rwa [scout_spec])

theorem total_light_bound (d : Lights E) :
    |htotal d| ≤ std (Fintype.card (Port E) : ℝ) * hvnorm d := by
  have h : ∀ i, |d i| ≤ hvnorm d := entry_le_hvnorm d
  standardize with h
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.abs_sum_le_sum_abs d Finset.univ).trans (Finset.sum_le_sum fun i _ => h i)

theorem balance_cost (d : Lights E) (h : hvnorm d ≼ 1) :
    hvnorm (balance E k d) ^ 2 =ₐ[Q 99] hvnorm d ^ 2 := by
  have : hvnorm (balance E k d) ^ 2 = hvnorm d ^ 2 + htotal d ^ 2 / Q 100 := by
    rw [balance_sq]; standardize; rfl
  trop [total_light_bound E d]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
