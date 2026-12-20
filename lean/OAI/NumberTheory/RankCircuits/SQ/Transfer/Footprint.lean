/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Release
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Footfall

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs
variable {i : k.Rix}

theorem eye_slice (h : k.Hit s i)
    {a b : ℝˢ} (ab : a ≤ b)
    (out : ¬ ((k.low s i).a ≤ a ∧ a ≤ (k.low s i).b))
    (out' : ¬ ((k.low s i).a ≤ b ∧ b ≤ (k.low s i).b)) :
    (k.tuned s i (k.base (k.prime i))).comp
        ((z.radY s (k.prime i) (k.base (k.prime i))).slice a b) =
      if k.Catch s i a b then k.tuned s i (k.base (k.prime i)) else 0 := by
  rw [k.ready_base.canon (k.distant i), k.tuned_canon hs.live, Hom.comp_assoc]
  suffices e : (k.lo s i).comp ((z.radY s (k.prime i) .canon).slice a b) =
      if k.Catch s i a b then k.lo s i else 0 by rw [e]; split <;> ext <;> simp
  unfold lo node Plates.loOn
  rw [Hom.comp_assoc, RadialView.slice_intertwine (z.resY_radY hs.live h.low_le (k.has i) z.valid_canon)]
  have r := z.radY_on (hs.live.mono h.low_le) (k.has i) z.valid_canon
  unfold RadialView.slice
  split
  · rename_i c; rw [r.of_le c.1,r.of_ge c.2,sub_zero, Hom.id_comp]
  · have w : b ≤ (k.low s i).a ∨ (k.low s i).b ≤ a := by xtrop
    rcases w with l | g
    · rw [r.of_le l,r.of_le (ab.trans l)]; ext; simp
    · rw [r.of_ge g,r.of_ge (g.trans ab)]; ext; simp

theorem dry_pixel (h : k.Hit s i)
    {a b : ℝˢ} (ab : a ≤ b)
    (out : ¬ ((k.low s i).a ≤ a ∧ a ≤ (k.low s i).b))
    (out' : ¬ ((k.low s i).a ≤ b ∧ b ≤ (k.low s i).b))
    (x U) :
    (k.pixel s (((z.rad s).slice a b).image U) i).dim ≤
        (if k.Catch s i a b then (k.pixel s U i).dim else 0) +
        (bronze k s x).refund (bronze k s x) ((z.rad s).slice a b) U ⊥ (k.prime i) := by
  have p := z.slot_spec_rad hs.live (k.has i) x x (k.worn_base _ (k.has i))
  let y := (z.radY s (k.prime i) (k.base (k.prime i))).slice a b
  have q : (bronze k s x).Spec (bronze k s x) (k.prime i) ((z.rad s).slice a b) y :=
    (p b).sub (p a)
  rw [← k.peek_slot hs.live x k.ready_base, ← k.peek_slot hs.live x k.ready_base,
    q.refund_eq, (bronze k s x).red_bot (k.has i), Hom.pass,Hom.pass,sup_bot_eq,sup_bot_eq]
  unfold Correction.Port.peek
  let E := k.tuned s i (k.base (k.prime i))
  refine (Sub.dim_le_add_leak _ _).trans (add_le_add ?_ (E.leak_image_le _ _))

  rw [← Hom.image_comp]
  have eq : E.comp y = if k.Catch s i a b then E else 0 := hs.eye_slice h ab out out'
  rw [eq]; split
  · exact le_rfl
  · simp

    have e (X Y : z.H.Obj) (U : X.Sub) : (0 : X ⟶ₕ Y).image U = ⊥ := by
      apply bot_unique
      rw [Hom.image_le]
      intro g v _
      simp
    rw [e,Sub.dim_bot]

theorem pixel_slice {a b : ℝˢ} (ab : a ≤ b) (i : k.Rix) (x U) :
    (k.pixel s (((z.rad s).slice a b).image U) i).dim ≤
        (if k.Catch s i a b then (k.pixel s U i).dim else 0) +
        (bronze k s x).refund (bronze k s x) ((z.rad s).slice a b) U ⊥ (k.prime i) +
        (k.wets s a i + k.wets s b i) := by
  have t := (bronze k s x).refund_nonneg (bronze k s x) ((z.rad s).slice a b) U ⊥ (k.prime i)
  have c := (k.pixel s U i).dim_nonneg
  have d := (k.pixel s (((z.rad s).slice a b).image U) i).dim_le
  have n := (k.node s i).dim_nonneg
  rw [wets,wets]

  by_cases h : k.Hit s i
  · by_cases g : (k.low s i).a ≤ a ∧ a ≤ (k.low s i).b
    · rw [ite_eq_left g]; split_ifs <;> cash
    by_cases g' : (k.low s i).a ≤ b ∧ b ≤ (k.low s i).b
    · rw [ite_eq_left g']; split_ifs <;> cash
    rw [ite_eq_right g,ite_eq_right g', add_zero,add_zero]
    exact hs.dry_pixel h ab g g' x U
  · split_ifs <;> cash [k.miss_dim h]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
