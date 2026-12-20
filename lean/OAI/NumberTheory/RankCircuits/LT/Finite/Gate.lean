module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Hinge
public import OAI.NumberTheory.RankCircuits.LT.Base.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma upper_mem_iw {x : v.F} : upper x ∈ v.iw ↔ ‖x‖ ≤ 1 := by
  simp [mem_iw, upper_mem_ballG]

lemma diagA_mem_iw {z : v.Fˣ} : diagA z ∈ v.iw ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_iw, diagA_mem_ballG]

lemma diagD_mem_iw {z : v.Fˣ} : diagD z ∈ v.iw ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_iw, diagD_mem_ballG]

def weft : GL2 v.F := ⟨0,1,1,0,by simp⟩

lemma weft_sq : v.weft * v.weft = 1 := by ext <;> simp [weft]

lemma weft_inv : v.weft⁻¹ = v.weft := (eq_inv_of_mul_eq_one_left v.weft_sq).symm

lemma weft_diagA (x : v.Fˣ) : v.weft * diagA x = diagD x * v.weft := by ext <;> simp [weft]

lemma weft_diagD (x : v.Fˣ) : v.weft * diagD x = diagA x * v.weft := by ext <;> simp [weft]

lemma weft_mem : v.weft ∈ v.ballG := by simp [mem_ballG, val_det, weft]

def gate : GL2 v.F := v.weft * diagA v.pi

lemma weft_gate : v.weft * v.gate = diagA v.pi := by rw [gate, ← mul_assoc, weft_sq, one_mul]

lemma gate_weft : v.gate * v.weft = diagD v.pi := by
  rw [gate, weft_diagA, mul_assoc, weft_sq, mul_one]

lemma gate_sq : v.gate * v.gate = scalar v.pi := by
  conv_lhs => lhs; rw [gate, weft_diagA]
  rw [mul_assoc, weft_gate]
  ext <;> simp

private lemma gate_norm (h : Good K p) {x} (hx : x ∈ v.iw) :
    v.gate⁻¹ * x * v.gate ∈ v.iw := by
  obtain ⟨ha,hb,_,hd,ht⟩ := mem_ballG.mp hx.1
  have hc := hx.2
  have t : det (v.gate⁻¹ * x * v.gate) = det x := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (det x), inv_mul_cancel_right]
  have c' : ‖x.b * p.val‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left v.norm_p_pos.le hb).trans_lt v.norm_p_lt_one
  have b' : ‖(p.val : v.F)‖⁻¹ * ‖x.c‖ ≤ 1 := by
    rwa [inv_mul_le_iff₀ v.norm_p_pos, mul_one, ← h.bound]
  rw [mem_iw, mem_ballG, t, gate, mul_inv_rev, v.weft_inv, ← map_inv]
  have d' : (p.val : v.F)⁻¹ * x.d * p.val = x.d := by
    rw [mul_comm _ x.d, inv_mul_cancel_right₀ (norm_pos_iff.mp v.norm_p_pos)]
  rw [norm_mul] at c'
  simp [weft, -map_inv, d']
  exact ⟨⟨hd,b',c'.le,ha,ht⟩,c'⟩

lemma eI_gate (h : Good K p) : Commute v.eI (point (v.place.postG v.gate)) := by
  rw [← push_point v.place.continuous_postG]
  refine Commute.map (show Commute (Amp.sub v.iw) (point v.gate) from ?_)
    (pushHom _ v.place.continuous_postG)
  refine (avg_sub v.iw_compact).commutes_normalizing _ (fun x => ⟨fun hx => ?_, v.gate_norm h⟩)
  have := v.gate_norm h hx
  rwa [← mul_assoc, ← mul_assoc, ← mul_inv_rev, mul_assoc, gate_sq,
    mul_assoc, (scalar_commute ..).symm.eq, inv_mul_cancel_left] at this

lemma gate_sq_global : point (v.place.postG v.gate) * point (v.place.postG v.gate) = v.Z := by
  rw [← point_mul, ← map_mul, gate_sq, Place.postG_scalar, Z, P]

lemma weft_gate_global : point (v.place.postG v.weft) * point (v.place.postG v.gate) =
    point (diagA v.P) := by
  rw [← point_mul, ← map_mul, weft_gate, Place.postG_diagA, P]

lemma T_gate : v.T =
    (v.rootQ + v.rootQ⁻¹) • (v.eK * point (v.place.postG v.gate) * v.eK) := by
  rw [T, ← weft_gate_global, ← mul_assoc, v.eK_mul_point v.weft_mem]

lemma Z_mul_star_T : v.Z * star v.T = v.T := by
  rw [T_gate, star_smul, star_mul, star_mul, star_point, star_eK, mul_smul_comm,
      (v.Z_commute _).left_comm, ← mul_assoc v.Z, ← gate_sq_global,
      ← point_mul, ← point_mul, mul_inv_cancel_right, mul_assoc]
  simp [rootQ]

lemma star_T : star v.T = star v.Z * v.T := by
  conv_rhs => rw [← Z_mul_star_T, ← mul_assoc, star_Z_mul_Z, one_mul]

lemma T_commute_star : Commute v.T (star v.T) := by
  rw [star_T]
  simpa using ((v.Z_commute (star v.T)).symm.star_star).mul_right (.refl _)

end Spot

end OAI.NumberTheory.RankCircuits.LT
