/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Tone

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param

section
omit [PlaceAPI]

private theorem scale_bounds {r x y ε : ℝˢ} (p : 0 < ε) :
    2*(x-y)^2 - 4*|x-y|^3*ε ≤ turnD r (x*ε) (y*ε)/ε^2 ∧
      turnD r (x*ε) (y*ε)/ε^2 ≤ 2*(x-y)^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos p), div_le_iff₀ (sq_pos_of_pos p)]
  have h := turnD_bounds r (x*ε) (y*ε)
  rw [← sub_mul,abs_mul,abs_of_pos p,mul_pow,mul_pow] at h
  constructor
  · exact le_trans (le_of_eq (by ring)) h.1
  · exact le_trans h.2 (le_of_eq (by ring))

private theorem scale_st {r x y ε : ℝˢ} {a b : ℝ}
    (hx : HasSt x a) (hy : HasSt y b) (p : 0 < ε) (t : ε ≺ 1) :
    HasSt (turnD r (x*ε) (y*ε)/ε^2) (2*(a-b)^2) := by
  have k : HasSt (2*(x-y)^2) (2*(a-b)^2) :=
    HasSt.mul (.ofNat _) ((hx.sub hy).pow _)
  exact AlmostEq.trans (by trop [scale_bounds (r:=r) (x:=x) (y:=y) p,hx.bdd,hy.bdd]) k

end

namespace Cab.Tone

variable {F : Cab z} {ξ ε : ℝˢ} {s : Slot}
variable {x y u : ℝˢ} {a b c : ℝ}


theorem dart_sq (t : F.Tone ξ ε) (h : Treble ξ s) (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (((F.dart s (x*ε)).nd (F.dart s (y*ε))^2).val / ε^2) (2*(a-b)^2) := by
  apply AlmostEq.trans _ (scale_st (r:=std z.rankR) hx hy t.pos t.tiny)
  rw [F.dart_orbit,F.dart_orbit,div_eq_mul_inv, div_eq_mul_inv]
  have k := t.orbit h _ _ (ns_turn (x:=x*ε) (by trop [t.tiny,hx.bdd]))
    (ns_turn (x:=y*ε) (by trop [t.tiny,hy.bdd]))
  have j := k.mul_right (show (ε^2)⁻¹ ≼ₐ[ε⁻¹] 1 by trop)
  unfold turnD
  trop only [j]

theorem dart_tail (t : F.Tone ξ ε) (h : Treble ξ s)
    (hx : HasSt x a) (hy : HasSt y b) (hu : HasSt u c) :
    HasSt (((F.dart s (x*ε)).ntail (F.dart s (y*ε)) (Camp.main.G.res (u*ε))).val/ε)
      (Normal.tail (Real.sqrt 2 * |a-b|) c) := by
  let d := hsqrt (turnD (std z.rankR) (x*ε) (y*ε))
  have k : HasSt (ε⁻¹ * d) (Real.sqrt 2 * |a-b|) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

    have e (z' : ℝˢ) : ε⁻¹ * hsqrt z' = hsqrt (z' / ε^2) := by
      have p := t.pos
      standardize with p
      rw [div_eq_mul_inv,mul_comm z',Real.sqrt_mul (by positivity),
        Real.sqrt_inv,Real.sqrt_sq p.le]
    unfold d
    rw [e]
    exact ((near_real.mpr (scale_st hx hy t.pos t.tiny)).map
      Real.continuous_sqrt.continuousAt).almost
  have m := bell_scale d (u*ε) (inv_nonneg.mpr t.pos.le)
  rw [mul_comm u ε,inv_mul_cancel_left₀ t.pos.ne',mul_comm ε u] at m
  apply AlmostEq.trans _ (bell_st k hu)
  rw [m,div_eq_mul_inv,mul_comm]
  have j := (t.angle h (x*ε) (y*ε) (u*ε) (by trop [hx.bdd,t.tiny])
    (by trop [hy.bdd,t.tiny]) (by trop [hu.bdd,t.tiny])).mul_left
      (show ε⁻¹ ≼ₐ[ε⁻¹] 1 by trop)
  unfold d
  trop only [j]
