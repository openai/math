module
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

structure Duet (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    extends Flight K L where
  two : d = 2

namespace Duet
variable (t : Duet K L)
variable (v : Spot K r)

abbrev Over := {w : Spot L r // w.under t.i = v}

lemma over_nonempty : Nonempty (t.Over v) :=
  (Spot.under_surjective t.i v).elim fun w h => ⟨⟨w,h⟩⟩

abbrev J := (w : t.Over v) → w.val.F

scoped instance : Nonempty (t.Over v) := t.over_nonempty v

@[no_expose] def ι : v.F →+* t.J v :=
  RingHom.pi (fun w => Spot.map t.i w.property)

@[no_expose] def ear : Ade L →+* t.J v :=
  RingHom.pi (fun w => w.val.place.read)

lemma ι_apply (x : v.F) (w : t.Over v) :
    t.ι v x w = Spot.map t.i w.property x := by rfl

lemma ear_apply (x : Ade L) (w : t.Over v) : t.ear v x w = w.val.place.read x := by rfl

@[fun_prop] lemma continuous_ear : Continuous (t.ear v) :=
  continuous_pi (fun w => w.val.place.continuous_read)

lemma ι_ear (x : Ade K) :
    t.ι v (v.place.read x) = t.ear v (Ade.map t.i x) := by
  funext w
  rw [ι_apply, ear_apply, Place.read_def,Place.read_def,Ade.map_apply]
  exact Spot.map_read _ _ _

lemma ext {x y : Ade L}
    (h : ∀ v : Place K, t.ear v.spot x = t.ear v.spot y) : x = y :=
  Ade.ext_place fun w => congrFun (h (w.under t.i)) ⟨w.spot,rfl⟩

lemma norm_ι (x : v.F) : ‖t.ι v x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro w
    rw [ι_apply,Spot.map_norm]
  · obtain ⟨w⟩ := t.over_nonempty v
    simpa only [ι_apply,Spot.map_norm] using norm_le_pi_norm (t.ι v x) w

lemma ι_inj : Function.Injective (t.ι v) := (t.ι v).injective

@[fun_prop] lemma continuous_ι : Continuous (t.ι v) :=
  continuous_pi (fun _ => Spot.continuous_map ..)

lemma norm_ι_mul (x : v.F) (y : t.J v) :
    ‖t.ι v x * y‖ = ‖x‖ * ‖y‖ := by
  apply le_antisymm
  · simpa only [norm_ι] using norm_mul_le (t.ι v x) y
  by_cases hx : x = 0
  · simp [hx]
  have h := norm_mul_le (t.ι v x⁻¹) (t.ι v x * y)
  rw [norm_ι,norm_inv,← mul_assoc,← map_mul,inv_mul_cancel₀ hx,map_one,one_mul] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hx)).mp h

@[no_expose] def post : t.J v →* Ade L where
  toFun x := ∏ w : t.Over v, w.val.place.post (x w)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

lemma post_def (x : t.J v) : t.post v x = ∏ w : t.Over v, w.val.place.post (x w) := by rfl

@[fun_prop] lemma continuous_post : Continuous (t.post v) := by
  change Continuous (fun x : t.J v => ∏ w : t.Over v, w.val.place.post (x w))
  exact continuous_finsetProd _ (fun w _ =>
    w.val.place.continuous_post.comp (continuous_apply w))

lemma ear_post (x : t.J v) : t.ear v (t.post v x) = x := by
  funext w
  rw [ear_apply,post_def,map_prod,Finset.prod_eq_single w]
  · exact Place.read_post ..
  · intro u _ ne
    exact Place.read_post_of_ne (fun h => ne (Subtype.ext (by simpa using h.symm))) _
  · simp

lemma ear_surj : Function.Surjective (t.ear v) := fun x => ⟨_, t.ear_post v x⟩

lemma under_place (w : t.Over v) :
    w.val.place.under t.i = v.place :=
  congrArg Spot.place w.property

variable {v} {r' : Row} {v' : Spot K r'}

lemma ear_post_ne (h : v'.place ≠ v.place) (x : t.J v) :
    t.ear v' (t.post v x) = 1 := by
  funext w
  rw [ear_apply,post_def,map_prod]
  exact Finset.prod_eq_one (fun u _ => Place.read_post_of_ne
    (fun e => h (by rw [← t.under_place _ w, e, t.under_place])) _)

variable (v)

/-- Additive insertion. -/
@[no_expose] def send : t.J v →+ Ade L where
  toFun x := ∑ w : t.Over v, w.val.place.send (x w)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma send_def (x : t.J v) :
    t.send v x = ∑ w : t.Over v, w.val.place.send (x w) := by rfl

@[fun_prop] lemma continuous_send : Continuous (t.send v) := by
  change Continuous (fun x : t.J v => ∑ w : t.Over v, w.val.place.send (x w))
  exact continuous_finsetSum _ (fun w _ =>
    w.val.place.continuous_send.comp (continuous_apply w))

lemma ear_send (x : t.J v) : t.ear v (t.send v x) = x := by
  funext w
  rw [ear_apply,send_def,map_sum,Finset.sum_eq_single w]
  · exact Place.read_send ..
  · intro u _ ne
    exact Place.read_send_of_ne (fun h => ne (Subtype.ext (by simpa using h.symm))) _
  · simp

variable {v}

lemma ear_send_ne (h : v'.place ≠ v.place) (x : t.J v) :
    t.ear v' (t.send v x) = 0 := by
  funext w
  rw [ear_apply,send_def,map_sum]
  exact Finset.sum_eq_zero (fun u _ => Place.read_send_of_ne
    (fun e => h (by rw [← t.under_place _ w, e, t.under_place])) _)

variable (v)

lemma ext_at {x y : Ade L} (h : t.ear v x = t.ear v y)
    (h' : ∀ w : Place K, w ≠ v.place → t.ear w.spot x = t.ear w.spot y) : x = y :=
  t.ext fun w => by
    by_cases hw : w = v.place
    · subst w; exact h
    · exact h' w hw

lemma send_mul (x : t.J v) (y : Ade L) :
    t.send v x * y = t.send v (x * t.ear v y) := by
  refine t.ext_at v ?_ (fun w h => ?_)
  · rw [map_mul,ear_send,ear_send]
  · rw [map_mul,t.ear_send_ne (v':=w.spot) h,t.ear_send_ne (v':=w.spot) h,zero_mul]

abbrev ιU := Units.map (t.ι v).toMonoidHom
abbrev earU := Units.map (t.ear v).toMonoidHom
abbrev postU := Units.map (t.post v)

@[fun_prop] lemma continuous_ιU : Continuous (t.ιU v) :=
  Units.continuous_map (t.continuous_ι v)

@[fun_prop] lemma continuous_earU : Continuous (t.earU v) :=
  Units.continuous_map (t.continuous_ear v)

@[fun_prop] lemma continuous_postU : Continuous (t.postU v) :=
  Units.continuous_map (t.continuous_post v)

lemma earU_postU (x : (t.J v)ˣ) : t.earU v (t.postU v x) = x :=
  Units.ext (t.ear_post ..)

lemma post_ι (x : v.F) :
    t.post v (t.ι v x) = Ade.map t.i (v.place.post x) := by
  refine t.ext_at v ?_ (fun w h => ?_)
  · rw [ear_post, ← ι_ear,Place.read_post]
  · rw [t.ear_post_ne (v':=w.spot) h, ← ι_ear,
        Place.read_post_of_ne (w:=w.spot.place) h, map_one]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
