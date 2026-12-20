module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Render
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Balance
public import OAI.NumberTheory.RankCircuits.LT.Finite.Action

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


variable {b} (h : b.Clean p) (v : Spot K (some p)) (g : GL2 (Ade K))
include h

lemma Clean.sph [CFT.Global] : v.eK.act b.theta = b.theta :=
  (v.eK_act_fixed b.continuous_theta).mpr (h.fixed v)

variable (b) in
private def tuck (z : t.J v → ℂ) (u : (Ade L)ˣ) (x : L) :=
  b.gain u * b.rest v g (u.val * Ade.diag x) * z (t.ear v (u.val * Ade.diag x))

private lemma render_peal [CFT.Global] :
    t.Render (det g * v.P) (b.tuck v g
      (fun y => v.rootQ⁻¹ * t.peal v (v.place.readG g) y))
      (v.T.act b.theta g) := by
  have piece (k : GL2 v.F) (d : det k = v.pi) :
      t.Render (det g * v.P)
        (b.tuck v g (t.clang v (v.place.readG g * k)))
        (b.theta (g * v.place.postG k)) := by
    have r := b.render (g * v.place.postG k)
    rw [map_mul,Place.det_postG,d] at r
    refine r.change (fun u x => ?_) rfl
    rw [string_def,b.packet_tune,h.note,tuck,mul_assoc]
  refine (((render_sum v.reps (fun s => piece (upper s * diagA v.pi) (by simp))).add
    (piece (diagD v.pi) (by simp))).mul v.rootQ⁻¹).change ?_ ?_

  · intro u x
    simp only [tuck,peal,← Finset.mul_sum,← mul_add]
    rw [mul_left_comm]
  · rw [v.T_act (h.good.under t.i) b.continuous_theta (h.sph v)]
    simp only [map_mul,mul_assoc,← Place.postG_diagA,← Place.postG_diagD,Spot.P]

private lemma render_pip (s : t.Split v) (w : t.Over v) :
    t.Render (det g * v.P)
      (b.tuck v g (fun y => v.rootQ * t.clang v (v.place.readG g)
        ((t.pip v w)⁻¹.val * y)))
      (b.χ w.val.P * b.theta g) := by
  let P := t.pip v w
  let W := t.postU v P
  have d : t.qU v P = v.pi := t.qU_pip v s w
  have n : t.Hit v.P W := by
    have := t.hit_norm W
    rwa [NAU_postU,d] at this
  have scale : v.rootQ * b.gain W = b.χ w.val.P := by
    rw [gain_post,d,v.pi_mass,Real.sqrt_inv,postU_pip,← mul_assoc, Complex.ofReal_inv]
    change v.rootQ * v.rootQ⁻¹ * _ = _
    rw [mul_inv_cancel₀ v.rootQ_ne_zero,one_mul]
  rw [← scale]
  refine (((b.render g).transmit v.P W n).mul (v.rootQ * b.gain W)).change
    (fun u x => ?_) rfl
  have Wm : W⁻¹.val = t.post v P⁻¹.val := by
    unfold W
    rw [← map_inv]; rfl
  rw [string_def,Units.val_mul,Wm,mul_assoc (t.post v _),b.packet_post,
      h.note,mul_assoc,← mul_assoc (b.gain W),← map_mul,mul_inv_cancel_left]
  unfold tuck

  dsimp only [P]
  ring

omit [CFT.Post] in
private lemma twin_pitch (s : t.Split v) (w : t.Over v) :
    b.χ (t.twin v w).val.P = (b.χ w.val.P)⁻¹ := by
  have e : w.val.P * (t.twin v w).val.P = Ade.mapU t.i v.P := by
    rw [← t.postU_pip v,← t.postU_pip v,← map_mul,t.pip_mul v s]
    exact Units.ext (t.post_ι v _)
  apply mul_left_cancel₀ (b.χ_ne w.val.P)
  rw [← map_mul,e,h.res,ite_eq_left s,mul_inv_cancel₀ (b.χ_ne _)]

lemma Clean.hears [CFT.Global] (w : t.Over v) :
    v.T.act b.theta = (if t.Split v then b.χ w.val.P + (b.χ w.val.P)⁻¹ else 0) • b.theta := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul]
  have r := render_peal h v x
  split
  next s =>
    rw [← twin_pitch h v s w,add_mul]
    refine r.compare ((render_pip h v x s w).add (render_pip h v x s _)) ?_
    intro u y
    simp only [tuck,t.peal_split v h.good s w]
    rw [← v.rootQ_sq,sq,mul_assoc v.rootQ, inv_mul_cancel_left₀ v.rootQ_ne_zero]
    ring
  next s =>
    rw [zero_mul]
    refine r.compare render_zero ?_
    intro u y
    simp [tuck,t.peal_nonsplit v h.good s]

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
