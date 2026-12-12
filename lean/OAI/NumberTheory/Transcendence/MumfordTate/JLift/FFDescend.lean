module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFCone

/-!
# Cyclic descent

A periodic tuple with Tate twists comes from BC, and its endpoint relation
becomes a Frobenius relation there.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p

local notation "C" => BT p O ⊤
local notation "V" => AC p O


open IsUltrametricDist

namespace Frame

variable (M : Frame p)

lemma bd_shift (x) : M.bd (M.shift x) = BT.toBD p (BT.φ x) := by
  rw [bd_eval,eval_shift,BT.toBD_def]

private lemma ready {x y z} (hx : x ∈ M.cone)
    (hy : M.hi x = M.lo y) (hz : M.hi y = M.lo z) :
    ∃ a : BC p, (a : BD p) = M.bd y ∧ (BC.φ a : BD p) = M.bd z := by
  obtain ⟨y',b,h,e,g⟩ := M.successor hx
  obtain rfl := M.lo_injective (hy.symm.trans h)
  obtain rfl := M.lo_injective (hz.symm.trans g)
  exact ⟨BC.inc b, by rw [BC.coe_inc,BT.toBD_def,bd_eval,e],
    by rw [BC.φ_inc,BC.coe_inc,bd_shift]⟩

variable {h : ℕ} [NeZero h]
local notation "I" => ZMod h

private lemma descend_small (c : I → ℚ_[p]) (hc : ∀ i, c i ≠ 0)
    (hb : ∀ i, ‖c i‖ ≤ (p : ℝ)⁻¹) (x : I → M.A)
    (hx : ∀ i, M.hi (x i) = c i • M.lo (x (i+1))) :
    ∃ y : I → BC p, (∀ i, (y i : BD p) = M.bd (x i)) ∧
      ∀ i, BC.φ (y i) = c i • y (i+1) := by
  obtain ⟨R,hR⟩ := exists_gt ‖x‖
  have cone := M.cone_family _ c hb x hx R ((norm_nonneg _).trans_lt hR)
    (fun i => (norm_le_pi_norm x i).trans hR.le)
  have ex i : ∃ a : BC p, (a : BD p) = M.bd (x i) ∧
      (BC.φ a : BD p) = M.bd (c i • x (i+1)) := by
    refine M.ready (M.cone.smul_mem (cone (i-1)) ((c (i-1))⁻¹)) ?_ ?_
    · rw [map_smul,hx,inv_smul_smul₀ (hc _),sub_add_cancel]
    · rw [map_smul,hx]
  choose y e g using ex
  refine ⟨y,e,fun i => Subtype.ext ?_⟩
  rw [g,map_smul, ← e]; rfl

lemma descend (d : I → ℤ) (x : I → M.A)
    (hx : ∀ i, M.hi (x i) = (p : M.L) ^ d i * M.lo (x (i+1))) :
    ∃ y : I → BC p, (∀ i, (y i : BD p) = BD.inc p (M.eval (x i))) ∧
      ∀ i, BC.φ (y i) = ((p : ℚ_[p]) ^ d i) • y (i+1) := by
  obtain ⟨b,hb⟩ := (Set.finite_range d).bddBelow
  obtain ⟨n,hn⟩ := exists_nat_ge (1 - b)
  let e := eps p
  let c i := pc p (n + d i)
  have hc i : ‖c i‖ ≤ (p : ℝ)⁻¹ := by
    have h : b ≤ d i := hb (Set.mem_range_self _)
    rw [norm_pc]
    have hp := (primeFacts p).2
    simpa using zpow_le_zpow_right_of_le_one₀ (inv_pos.mpr hp.2.1) hp.2.2.le
      (by omega : 1 ≤ (n : ℤ) + d i)
  obtain ⟨z,hz,g⟩ := M.descend_small c (fun _ => pc_ne _) hc (fun i => M.t e ^ n * x i)
    (fun i => by
      rw [map_mul,map_mul,map_pow,map_pow,hi_t,mul_pow,hx,mul_mul_mul_comm,Algebra.smul_def,
        pc_alg,zpow_add₀ M.p_ne,zpow_natCast])
  have u := (BC.t_unit e).pow n
  choose y hy using (fun i => u.dvd (a:=z i))
  refine ⟨y,fun i => ?_,fun i => ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero n (BD.t_ne e))
    have h := hz i
    rw [hy,map_mul,map_pow,bd_t,← BC.coe_t] at h
    rw [← BC.coe_t, ← bd_eval]
    exact h
  · apply (u.map BC.φ).mul_right_inj.mp
    rw [← map_mul, ← hy,g,hy,map_pow,BC.φ_t,mul_pow]
    unfold c
    rw [pc_add,pc_nat,pc_val,Algebra.smul_def,Algebra.smul_def,map_mul,map_pow,map_natCast]
    ring

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
