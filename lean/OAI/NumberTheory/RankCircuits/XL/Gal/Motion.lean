module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

namespace Resid

/-- A tangent with fixed determinant. -/
structure Jet (r : Resid χ) (d : G → Mat (ZMod p)) : Prop where
  continuous : Continuous d
  mul (g h) : d (g*h) = d g * r.rho h + r.rho g * d h
  det (g) : (d g * r.rho g⁻¹).trace = 0

def tangent (r : Resid χ) : Submodule (ZMod p) (G → Mat (ZMod p)) where
  carrier := {d | r.Jet d}
  zero_mem' := by
    refine ⟨continuous_const, ?_, ?_⟩ <;> simp
  add_mem' {x y} hx hy := by
    refine ⟨hx.continuous.add hy.continuous, fun g h => ?_, fun g => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hx.mul, hy.mul,
        add_mul, mul_add, add_add_add_comm]
    · rw [Pi.add_apply, add_mul, Matrix.trace_add, hx.det, hy.det, add_zero]
  smul_mem' a x hx := by
    refine ⟨hx.continuous.const_smul a, fun g h => ?_, fun g => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hx.mul,
        smul_mul_assoc, mul_smul_comm, smul_add]
    · rw [Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul, hx.det, smul_zero]

variable {d : G → Mat (ZMod p)}

lemma mem_tangent : d ∈ r.tangent ↔ r.Jet d := Iff.rfl

namespace Jet

variable (hd : r.Jet d)

include hd

lemma one : d 1 = 0 := by
  have e := hd.mul 1 1
  rw [one_mul, map_one, one_mul, mul_one] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

def coc (hd : r.Jet d) (g : G) : sl p :=
  ⟨d g * r.rho g⁻¹, (mem_sl _).mpr (hd.det g)⟩

lemma coc_val (g : G) : (hd.coc g).val = d g * r.rho g⁻¹ := rfl

lemma coc_mul_rho (g : G) : (hd.coc g).val * r.rho g = d g := by
  rw [coc_val, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

lemma coc_mul (g h : G) : hd.coc (g*h) = hd.coc g + r.adj g (hd.coc h) := by
  apply Subtype.ext
  rw [Submodule.coe_add, adj_val, coc_val, coc_val, coc_val,
    hd.mul, add_mul, mul_inv_rev, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (r.rho h), ← map_mul, mul_inv_cancel, map_one, one_mul]

lemma isCocycle [ContinuousInv G] : r.IsCocycle hd.coc :=
  ⟨(hd.continuous.mul (r.continuous.comp continuous_inv)).subtype_mk _, hd.coc_mul⟩

end Jet

variable (r)

def cocMap [ContinuousInv G] (d : r.tangent) : r.cocycles :=
  let hd := mem_tangent.mp d.property
  ⟨hd.coc, hd.isCocycle⟩

lemma cocMap_injective [ContinuousInv G] : Function.Injective r.cocMap := by
  intro d e h
  have hd := mem_tangent.mp d.property
  have he := mem_tangent.mp e.property
  have hc : hd.coc = he.coc := congrArg Subtype.val h
  apply Subtype.ext
  funext g
  rw [← hd.coc_mul_rho, ← he.coc_mul_rho, hc]

def motion : Mat (ZMod p) →ₗ[ZMod p] (G → Mat (ZMod p)) where
  toFun x g := x * r.rho g - r.rho g * x
  map_add' x y := by
    funext g
    rw [Pi.add_apply, add_mul, mul_add, add_sub_add_comm]
  map_smul' a x := by
    funext g
    rw [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma motion_apply (x : Mat (ZMod p)) (g) :
    r.motion x g = x * r.rho g - r.rho g * x := rfl

lemma motion_trace (x : Mat (ZMod p)) (g) : (r.motion x g).trace = 0 := by
  rw [motion_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma motion_jet (x : Mat (ZMod p)) : r.Jet (r.motion x) := by
  refine ⟨(continuous_const.mul r.continuous).sub (r.continuous.mul continuous_const),
    fun g h => ?_, fun g => ?_⟩
  · rw [motion_apply, motion_apply, motion_apply, map_mul, sub_mul, mul_sub,
      mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]
  · rw [motion_apply, sub_mul, Matrix.trace_sub, mul_assoc, ← map_mul, mul_inv_cancel,
      Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul, sub_self]

def swing : sl p →ₗ[ZMod p] (G → Mat (ZMod p)) := r.motion.comp (sl p).subtype

lemma swing_def (x : sl p) : r.swing x = r.motion x.val := rfl

lemma swing_jet (x : sl p) : r.Jet (r.swing x) := r.motion_jet _

lemma swing_le : r.swing.range ≤ r.tangent := by rintro _ ⟨x,rfl⟩; exact r.swing_jet x

lemma swing_ker : r.swing.ker = r.fixSl := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker, mem_fixSl_comm, funext_iff]
  exact forall_congr' fun g => (sub_eq_zero.trans eq_comm)

lemma swing_finrank : Module.finrank (ZMod p) r.swing.range + r.h0 = 3 := by
  rw [h0, ← swing_ker, LinearMap.finrank_range_add_finrank_ker, finrank_sl]

lemma motion_swing (ht : (2 : ZMod p) ≠ 0) (x : Mat (ZMod p)) :
    r.motion x ∈ r.swing.range := by
  have h : x - (x.trace/2) • 1 ∈ sl p := by
    rw [mem_sl, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
  refine ⟨⟨_, h⟩, ?_⟩
  change r.motion (_ - _) = _
  have he : r.motion 1 = 0 := by ext; simp [motion_apply]
  rw [map_sub, map_smul, he, smul_zero, sub_zero]

lemma swing_coc (x : sl p) (g) :
    (r.swing_jet x).coc g = x - r.adj g x := by
  apply Subtype.ext
  rw [Submodule.coe_sub, adj_val, Jet.coc_val, swing_def, motion_apply, sub_mul,
    mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end Resid

end OAI.NumberTheory.RankCircuits.XL.Gal
