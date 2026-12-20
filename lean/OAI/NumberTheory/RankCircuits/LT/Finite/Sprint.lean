module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Flap
public import OAI.NumberTheory.RankCircuits.LT.Finite.Sluice
public import OAI.NumberTheory.RankCircuits.LT.Finite.Stamp
public import OAI.NumberTheory.RankCircuits.LT.Finite.Bright

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def sprint (m k : ℕ) : Amp (GL2 v.F) :=
  Amp.sub v.iw * point (v.leadD m k) * Amp.sub v.iw

lemma sprint_bright (m k : ℕ) : (v.sprint m k).Bright := by
  have a : (Amp.sub v.iw).Bright :=
    ⟨mass_sub_of_compact v.iw_compact, (sub_bound _).mono le_rfl (Set.subset_univ _)⟩
  exact (a.mul (bright_point _)).mul a

lemma sprint_mul (m k m' k' : ℕ) :
    v.sprint m k * v.sprint m' k' = v.sprint (m+m') (k+k') := by
  unfold sprint
  rw [← leadD_mul, point_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (Amp.sub v.iw) (Amp.sub _),
    sub_idem, mul_assoc _ (point (v.leadD m' k')), ← mul_assoc (Amp.sub v.iw) (point _) (point _),
    mul_assoc _ (point (v.leadD m' k'))]
  refine sluice v.iw_compact (v.leadD m k) (fun x hx => ?_)
  obtain ⟨y,hy,z,hz,e⟩ := v.leadD_front (m := m) (k := k)
    zero_le_one le_rfl (show x ∈ v.flap 1 by rwa [flap_one])
  obtain ⟨w,hw,u⟩ := v.leadD_back m' k' hz
  exact ⟨y,z,e,sub_right hy.1, by rw [← mul_assoc, ← point_mul, u, point_mul, mul_assoc,
    sub_left hw]⟩

def liftSprint (m k : ℕ) : Amp (GL2 (Ade K)) :=
  (v.sprint m k).push v.place.postG

private lemma liftSprint_mul (m k m' k' : ℕ) :
    v.liftSprint m k * v.liftSprint m' k' = v.liftSprint (m+m') (k+k') := by
  simp only [liftSprint, ← push_mul _ _ v.place.continuous_postG, sprint_mul]

lemma liftSprint_eq (m k : ℕ) :
    v.Z ^ k * v.U ^ m * v.eI = v.rootQ^m • v.liftSprint m k := by
  have eq (i j) :
      v.liftSprint i j = v.eI *
        point (scalar (v.P ^ j) * diagA (v.P ^ i)) * v.eI := by
    rw [liftSprint, sprint, push_mul _ _ v.place.continuous_postG,
      push_mul _ _ v.place.continuous_postG, push_point v.place.continuous_postG,
      leadD, map_mul, Place.postG_scalar, Place.postG_diagA, map_pow, map_pow v.place.postU, P, eI]
  have one : v.U = v.rootQ • v.liftSprint 1 0 := by
    rw [eq, pow_zero, pow_one, map_one, one_mul, U]
  induction m with
  | zero =>
    have e : v.Z ^ k = point (scalar (v.P ^ k)) := by
      rw [map_pow]
      exact (map_pow pointHom _ _).symm
    rw [pow_zero, pow_zero, mul_one, one_smul, eq, pow_zero, map_one, mul_one, ← e,
      ((v.Z_commute v.eI).pow_left k).symm.eq, mul_assoc, eI_mul_self]
  | succ m ih =>
    have step : v.Z ^ k * v.U ^ (m+1) * v.eI = v.Z ^ k * v.U ^ m * v.eI * v.U := by
      rw [pow_succ]
      simp only [mul_assoc, U_mul_eI, eI_mul_U]
    rw [step, ih, one, smul_mul_assoc, mul_smul_comm, smul_smul,
      liftSprint_mul, Nat.add_zero k, pow_succ]

lemma CI_lift (k n : ℕ) :
    v.CI k n =
      v.rootQ^(k*(n+2)) • v.liftSprint (k*(n+2)) 0 -
      ((v.size : ℂ)⁻¹^k * v.rootQ^(k*n)) • v.liftSprint (k*n) k := by
  rw [← liftSprint_eq, ← smul_smul, ← liftSprint_eq,
    pow_zero, one_mul, CI, sub_mul, smul_mul_assoc]

/-- Finite-order local isometry. -/
structure Ratchet (s : v.F →+* v.F) (d : ℕ) : Prop where
  pos : 0 < d
  norm : ∀ x, ‖s x‖ = ‖x‖
  per : ∀ x, s^[d] x = x

namespace Ratchet
variable {v} {s : v.F →+* v.F} {d : ℕ} (h : v.Ratchet s d)
include h

lemma cont : Continuous s := (AddMonoidHomClass.isometry_of_norm _ h.norm).continuous

lemma flap_invariant (r) : (Amp.sub (v.flap r)).push (GL2.map s) = Amp.sub (v.flap r) := by
  rw [sub_push_map (v.flap_compact r) (GL2.continuous_map h.cont)]
  congr 1
  have f (x) : GL2.map s x ∈ v.flap r ↔ x ∈ v.flap r := by
    simp [mem_flap, mem_iw, mem_ballG, h.norm]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (f _).mpr hy
  · intro hx
    let y := (GL2.map s)^[d.pred] x
    have e : GL2.map s y = x := by
      rw [← Function.iterate_succ_apply' (GL2.map s) (d.pred) x,
          Nat.succ_pred_eq_of_pos h.pos, iterate_glmap_fixed s h.per]
    exact ⟨y,(f y).mp (e.symm ▸ hx),e⟩

private lemma flap_rotate (r) (A : Amp (GL2 v.F)) :
    (Amp.sub (v.flap r) * A).push (stamp s d) =
    (A * Amp.sub (v.flap r)).push (stamp s d) := by
  rw [stamp_rotate s d h.cont h.per, h.flap_invariant]

/-- On twisted class tests the double coset reduces to lower triangular
averaging. -/
lemma sprint_reduce (m k : ℕ) (hm : 0 < m) :
    (v.sprint m k).push (stamp s d) =
      (point (v.leadD m k) * Amp.sub (v.flap 0)).push (stamp s d) := by
  let q := ‖(v.pi : v.F)‖ ^ m
  have q0 : 0 ≤ q := pow_nonneg (norm_nonneg _) _
  have q1 : q < 1 := pow_lt_one₀ (norm_nonneg _) (by simpa using v.norm_p_lt_one) hm.ne'
  let H i := v.flap (q^(i : ℕ))
  have desc (i) : H (i+1) ≤ H i :=
    v.flap_mono (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg q0 _) q1.le)

  have step (i) : (v.sprint m k).push (stamp s d) =
      (point (v.leadD m k) * Amp.sub (H i)).push (stamp s d) := by
    induction i with
    | zero =>
      rw [sprint, ← flap_one, mul_assoc, h.flap_rotate, mul_assoc, sub_idem]
      simp [H]
    | succ i ih =>
      refine ih.trans (sluice_rotate (Amp.push (stamp s d))
        (v.flap_compact _) (v.flap_compact _) (desc i) (h.flap_rotate _) _ ?_)
      intro x hx
      rw [pow_succ']
      obtain ⟨y,hy,z,hz,e⟩ := v.leadD_front (m := m) (k := k)
        (pow_nonneg q0 i) (pow_le_one₀ q0 q1.le) hx
      exact ⟨y,hy,z,v.flap_mono (mul_nonneg q0 (pow_nonneg q0 i)) hz,e⟩
  have cs := continuous_stamp _ d h.cont
  symm
  ext f hf
  rw [push_apply _ cs hf, point_mul_apply _ _ (by fun_prop)]
  refine eval_inter (v.flap_compact _) H desc (fun i => v.flap_compact _)
    (v.flap_inter q0 q1) (by fun_prop) _ (fun i => ?_)
  rw [step i, push_apply _ cs hf, point_mul_apply _ _ (by fun_prop)]

end Ratchet
end Spot

end OAI.NumberTheory.RankCircuits.LT
