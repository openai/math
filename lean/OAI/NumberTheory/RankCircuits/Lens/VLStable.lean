/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLModel
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {z : Station} {s : Slot} {p : HPrime} {θ : ℝˢ}
variable {X : z.C.Obj} {Y : z.H.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {R : X.Sub → Y.Sub}
variable {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y}

namespace VLModel
attribute [local trop_trigger hintCast] hintCast_hnatCast
variable {g : Scale} {d : z.G.R} {U V : X.Sub} {i : ℕˢ}
variable (h : VLModel z s p θ P v R E f)
include h

theorem fee_scaled_mono (gd : g ≤ z.d)
    (d0 : 0 ≤ d) (dm : g.Mod (d * s.hrate z.G).val)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i)) (e : U ⊆ₐ[g] V) :
    (d * (R U).leak (f i).range).val ≤ₐ[g.v]
      (d * (R V).leak (f i).range).val := by
  have t := mul_le_mul_of_nonneg_left (h.fee_lipschitz (i:=i) (m.mono gd) U V) d0
  rw [mul_sub,← mul_assoc,mul_left_comm d] at t
  rtrop only [dm, tm, m, gd, t, e.tiny]

theorem fee_scaled_congr (gd : g ≤ z.d)
    (d0 : 0 ≤ d) (dm : g.Mod (d * s.hrate z.G).val)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i)) (e : U ≡ₐ[g] V) :
    (d * (R U).leak (f i).range).val =ₐ[g.v]
      (d * (R V).leak (f i).range).val := by
  trop only [h.fee_scaled_mono gd d0 dm tm m e.1,h.fee_scaled_mono gd d0 dm tm m e.2]

theorem fee_scaled_add (gd : g ≤ z.d)
    (d0 : 0 ≤ d) (dm : g.Mod (d * s.hrate z.G).val)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i)) {j : ℕˢ} (n : g.Mod (z.fare p j))
    (e : (v (z.powMat p i)).image U ≡ₐ[g] U) :
    (d * (R U).leak (f (i+j)).range).val =ₐ[g.v]
      (d * (R U).leak (f i).range + d * (R U).leak (f j).range).val := by
  rw [h.cocycle_preimage (m.mono gd) (n.mono gd),mul_add]
  have e' : (v (z.powMat p i)).preimage U ≡ₐ[g] U := by
    conv_rhs => rw [← (h.bijective (i:=i) (m.mono gd)).1.preimage_image U]
    rw [Obj.Sub.eqAt_iff]; intro x; rw [Hom.mem_preimage,Hom.mem_preimage]
    exact Obj.Sub.eqAt_mem e.symm
  rtrop only [gd, h.fee_scaled_congr gd d0 dm tm n e']

private theorem iterate (gd : g ≤ z.d)
    (d0 : 0 ≤ d) (dm : g.Mod (d * s.hrate z.G).val)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i))
    (e : (v (z.powMat p i)).image U ≡ₐ[g] U)
    (mr : g.Mod (d * P.hlR s U).val) (ml : g.Mod (d * P.hl s U).val) :
    (z.G.res (z.fare p i) * (d * P.hlR s U)).val ≤ₐ[g.v]
      (d * (R U).leak (f i).range).val ∧
    (d * (R U).leak (f i).range).val ≤ₐ[g.v]
      (z.G.res (z.fare p i) * (d * P.hl s U)).val := by
  have c : g.Mod (z.G.res θ * (d * P.hlR s U)).val := by rtrop only [tm, gd, mr]
  have c' : g.Mod (z.G.res θ * (d * P.hl s U)).val := by rtrop only [tm, gd, ml]
  have gG : g ≤ z.G := by trop only [gd]
  have fare (n : ℕˢ) : z.fare p (n*i : ℕˢ) = n * z.fare p i := by
    standardize; push_cast; ring
  have mod (n : ℕˢ) (mn : g.Mod n) : g.Mod (z.fare p (n*i : ℕˢ)) := by
    rw [fare]; exact mn.mul m
  have lf : Legal f := h.legal
  apply slope_sandwich (f:=fun n => d * (R U).leak (f (n*i)).range)
    gG c c'
  · rw [zero_mul,h.zero, show (Hom.id Y).range = ⊤ by ext; simp [hx_mem]]
    simp
  · intro n mn
    have m' : z.d.Mod (z.fare p (n*i : ℕˢ)) := (mod n mn).mono gd
    have l := mul_le_mul_of_nonneg_left (h.fee_lower m' U) d0
    have r := mul_le_mul_of_nonneg_left (h.fee_upper m' U) d0
    rw [fare, Scale.res_mul (mn.mono gG) (m.mono gG)] at l r
    constructor
    · apply le_trans _ l; exact le_of_eq (by ring)
    · apply le_trans r; exact le_of_eq (by ring)
  · intro n mn
    rw [add_mul,one_mul,add_comm _ i]
    conv_rhs => rw [add_comm]
    exact h.fee_scaled_add gd d0 dm tm m (mod n mn) e

/-- Sharp VL fee under stability by the single scalar. A factor d
comparable to the slot's frequency can be included even for remote
slots whose ambient horizontal length is too tiny to observe directly. -/
theorem fee_sharp_scaled (gd : g ≤ z.d)
    (d0 : 0 ≤ d) (dm : g.Mod (d * s.hrate z.G).val)
    (tm : g.Mod θ) (m : g.Mod (z.fare p i))
    (um : g.Mod U.dim.val)
    (e : (v (z.powMat p i)).image U ⊆ₐ[g] U) :
    (d * (z.G.res (z.fare p i) * P.hl' s U)).val ≤ₐ[g.v]
      (d * (R U).leak (f i).range).val ∧
    (d * (R U).leak (f i).range).val ≤ₐ[g.v]
      (d * (z.G.res (z.fare p i) * P.hl s U)).val := by
  have e' := e.eq_of_approx_dim (by
    rw [(h.bijective (m.mono gd)).1.dim_image]; trop only)
  have r := h.cold.hl_le h.live.inRange U
  rw [← h.live.inRange.hrate] at r
  have ml : g.Mod (d * P.hl s U).val := by rtrop only [d0, dm, um, gd, r, h.cold.hl_nonneg U]
  have mr : g.Mod (d * P.hlR s U).val := by
    rtrop only [d0, gd, ml, U.dim_nonneg, h.cold.hlR_nonneg U,h.cold.hlR_eq U,h.cold.hl'_le U]
  obtain ⟨l,u⟩ := h.iterate gd d0 dm tm m e' mr ml
  rw [mul_left_comm d, mul_left_comm d _ (P.hl s U)]
  refine ⟨?_,u⟩
  rw [h.cold.hlR_eq,mul_sub,mul_sub] at l
  rtrop only [gd, l, dm, um, m]

end VLModel
end OAI.NumberTheory.RankCircuits.Square
