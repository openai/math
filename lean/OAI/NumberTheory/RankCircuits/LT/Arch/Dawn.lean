module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Zenith
import OAI.NumberTheory.RankCircuits.LT.Arch.Sky
public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor

/-!
# Zenith theorem
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open Kernel

variable (v : Spot ℚ none)

private def iso : ℝ →+* v.F := (v.real v.deg_rat).symm

private def send : GL2 ℝ →* GL2 (Ade ℚ) :=
  v.place.postG.comp (GL2.map (iso v))

private def embed : ℝˣ →* v.Fˣ := Units.map (iso v).toMonoidHom

private lemma iso_eq (t : ℝ) : iso v t = algebraMap _ _ t := by
  rw [iso, v.real_def]
  exact v.ground_symm _ _

private lemma dial_eq (x : ℝ) :
    Ade.dial ℚ x = v.place.postU (embed v (ray ℝ x)) := by
  apply Units.ext
  change Ade.post none (algebraMap _ _ (Real.exp x)) = v.place.post (iso v (ray ℝ x))
  rw [Place.post_def]
  apply congrArg (Ade.post none)
  change _ = v.post _
  apply B.ext_spot
  intro w
  obtain rfl : w = v := Subsingleton.elim ..
  rw [Spot.read_post, val_real_ray, iso_eq]
  exact w.read_algebraMap _

private lemma embed_pos (x : ℝ) : 0 < v.real v.deg_rat (embed v (ray ℝ x)) := by
  change 0 < v.real v.deg_rat ((v.real v.deg_rat).symm (ray ℝ x))
  rw [RingEquiv.apply_symm_apply, val_real_ray]
  exact Real.exp_pos _

private lemma send_scalar (u : ℝˣ) :
    send v (scalar u) = scalar (v.place.postU (embed v u)) := by
  rw [send,MonoidHom.comp_apply, map_scalar, Place.postG_scalar]
  rfl

public theorem zenith [GroundFloor] : Zenith := by
  constructor
  intro v f cf bd left odd center fixed a
  obtain ⟨C,b⟩ := bd
  let F x g := f (x * send v g)
  have cs : Continuous (send v) :=
    v.place.continuous_postG.comp (map_continuous (v.realG v.deg_rat).symm)
  have c : Continuous (Function.uncurry F) := cf.comp (continuous_fst.mul (cs.comp continuous_snd))
  have cx (x) : Continuous (F x) := c.comp (continuous_const.prodMk continuous_id)
  have p : Periodic 1 f := periodic_of left (fun x => by
    rw [dial_eq v, (scalar_commute x _).eq, center _ (embed_pos _ _)])
  have fodd x g : F x (g * scalar (-1)) = -F x g := by
    have e : embed v (-1) = -1 := Units.ext (by simp [embed])
    unfold F
    rw [map_mul, send_scalar, e, ← mul_assoc, odd]
  have eval h x : night.out h (F x) = f x := by
    rw [← h.real_eval_odd (cx x) (fodd x)]
    have l := congrFun (fixed h) x
    have r : h.ade v = h.real.push (send v) := h.ade_real v v.deg_rat
    rw [r, Amp.act, Amp.push_apply _ cs (by fun_prop)] at l
    exact l

  rw [← show iso v = algebraMap _ _ from RingHom.ext (iso_eq v)]
  have fl := floorAt ℚ zero_lt_one
  have := fl.light
  have := fl.openPos
  refine rise (room ℚ 1) F c (fun _ _ => b _) ?_ ?_ ?_ ?_ a
  · intro g h
    let A x := conj (F x g) * F x h
    have shift := fl.right (f := A) (by unfold A F; fun_prop)
      (fun γ x => by simp only [A, F, mul_assoc, p γ])
      ⟨C*C, fun x => by
        unfold A; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (b _) (b _) (norm_nonneg _) ((norm_nonneg _).trans (b 1))⟩
      (send v g)⁻¹
    simpa [A, F, mul_assoc] using shift.symm
  · intro x z g
    rw [(scalar_commute g _).eq]
    unfold F
    rw [map_mul, send_scalar, ← mul_assoc, center _ (embed_pos _ _)]
  · obtain ⟨h⟩ := knobs_exist
    intro x g k
    have act (g) : F x g = (night.out h).act (F x) g := by
      rw [Amp.act, show (fun y => F x (g*y)) = F (x * send v g) by ext; simp [F,mul_assoc]]
      exact (eval _ _).symm
    rw [act, night.act_rotate h k (cx x), ← act]
  · intro h x
    rw [eval]
    simp [F]

end Arch
end OAI.NumberTheory.RankCircuits.LT
