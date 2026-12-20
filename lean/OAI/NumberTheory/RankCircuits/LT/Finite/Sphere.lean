module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Ball
public import OAI.NumberTheory.RankCircuits.LT.Finite.Terrace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def rootQ : ℂ := (Real.sqrt v.size : ℝ)

def eK : Amp (GL2 (Ade K)) := (Amp.sub v.ballG).push v.place.postG

def Z : Amp (GL2 (Ade K)) := point (scalar v.P)

def T : Amp (GL2 (Ade K)) :=
  (v.rootQ + v.rootQ⁻¹) • (v.eK * point (diagA v.P) * v.eK)

lemma rootQ_sq : v.rootQ^2 = v.size := by
  rw [rootQ, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

lemma rootQ_ne_zero : v.rootQ ≠ 0 := by
  have : 0 < v.size := Nat.pow_pos p.prop.pos
  unfold rootQ
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr this)).ne'

lemma eK_avg : v.eK.Avg (v.ballG.map v.place.postG) :=
  (avg_sub v.ballG_compact).push v.place.continuous_postG

@[simp] lemma eK_mul_self : v.eK * v.eK = v.eK := v.eK_avg.idem

@[simp] lemma star_eK : star v.eK = v.eK := v.eK_avg.star_eq

lemma point_mul_eK {x} (hx : x ∈ v.ballG) :
    point (v.place.postG x) * v.eK = v.eK :=
  v.eK_avg.left _ ⟨x,hx,rfl⟩

lemma eK_mul_point {x} (hx : x ∈ v.ballG) :
    v.eK * point (v.place.postG x) = v.eK :=
  v.eK_avg.right _ ⟨x,hx,rfl⟩

lemma eK_act_fixed {f : GL2 (Ade K) → ℂ} (hf : Continuous f) :
    v.eK.act f = f ↔ ∀ g, ∀ k ∈ v.ballG, f (g * v.place.postG k) = f g := by
  rw [v.eK_avg.fixed_iff hf]
  simp

@[simp] lemma eK_mul_T : v.eK * v.T = v.T := by
  rw [T, mul_smul_comm, ← mul_assoc, ← mul_assoc, eK_mul_self]

@[simp] lemma T_mul_eK : v.T * v.eK = v.T := by
  rw [T, smul_mul_assoc, mul_assoc, eK_mul_self]

lemma Z_commute (A : Amp (GL2 (Ade K))) : Commute v.Z A :=
  (A.within_univ.commute_of_point fun _ _ =>
    (scalar_commute ..).symm.map pointHom).symm

@[simp] lemma star_Z_mul_Z : star v.Z * v.Z = 1 := by
  rw [Z, star_point, ← point_mul, inv_mul_cancel, point_one]

end Spot

end OAI.NumberTheory.RankCircuits.LT
