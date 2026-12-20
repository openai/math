module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Pitch
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Theme

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}


namespace Theta.Duet

open MeasureTheory

variable {t : Duet K L}

private lemma Note.zero_lower {v : Spot K r} (n : t.Note v)
    (g : GL2 v.F) (s : v.F) (u : t.J v) :
    (∫ x, Ade.ψ (t.send v (x*u)) *
       (n.play (lower s * g) x - v.ψ (s * (- (det g : v.F) * t.q v u)) * n.play g x)
       ∂(t.breath v)) = 0 := by
  let y := t.ι v (- (det g : v.F)) * t.bar v u
  have e x : Ade.ψ (t.send v (x*u)) = t.ping v (det g) y x := by
    have z := t.ψ_cross_slot v x (t.bar v u)
    rw [bar_bar] at z
    rw [← z,ping_comm,ping_def]
    unfold y
    rw [cross_right,neg_mul,neg_neg,mul_div_cancel_left₀ _ (det g).ne_zero]
  set c := v.ψ (s * (- (det g : v.F) * t.q v u))
  simp_rw [e, mul_sub,mul_left_comm _ c]
  have i k : Integrable (fun x => t.ping v (det g) y x * n.play k x) (t.breath v) :=
    (n.integrable k).mono
      (((t.continuous_ping v _ continuous_const continuous_id').mul
        (n.continuous_play continuous_const continuous_id')).aestronglyMeasurable)
      (.of_forall (fun _ => by simp [norm_ping]))
  rw [integral_sub (i _) ((i g).const_mul _),integral_const_mul,
      ← whirl_def,← whirl_def,n.play_lower, sub_eq_zero]
  have m : t.q v (t.bar v u) = t.q v u := by
    apply t.ι_inj v
    rw [ι_q,ι_q,bar_bar,mul_comm]
  have p : -s * t.q v y / (det g : v.F) = s * (- (det g : v.F) * t.q v u) := by
    rw [map_mul,q_ι,m]
    apply (div_eq_iff (det g).ne_zero).mpr
    ring
  rw [p]

namespace Baton

variable (b : t.Baton)
variable [CFT.Post]
variable (g : GL2 (Ade K)) (h : (Ade L)ˣ)

def lull (x : Ade L) := b.packet g (h.val * x)

lemma print : Print (b.lull g h) :=
  (b.feather.scale (continuous_const (y:=h))).print g

lemma harp_leaf :
    b.harp g h = b.gain h * leaf (b.lull g h) 0 := by
  rw [harp_def,leaf,← tsum_mul_left]
  exact tsum_congr fun _ => by rw [string_def,zero_add,lull]

private lemma factor (v : Spot K r) (s : v.F) (X : Ade L) (y : t.J v) :
    b.packet (lower (v.place.send s) * g) (X + t.send v y) =
      b.rest v g X * (b.note v).play (lower s * v.place.readG g) (t.ear v X + y) := by
  rw [b.packet_at v,map_add,ear_send,map_mul,map_lower,Place.read_send]
  congr 1
  refine b.rest_congr v fun w hw => ?_
  rw [map_add,t.ear_send_ne (v':=w.spot) hw,map_mul,map_lower,Place.read_send_of_ne hw]
  simp


lemma pitch_slot (a : L) (v : Spot K r) (s : v.F) :
    pitch (b.lull (lower (v.place.send s) * g) h) a =
      v.ψ (s * v.place.read (-(det g).val * t.NA (Ade.diag a * h⁻¹.val))) *
        pitch (b.lull g h) a := by
  set c := v.ψ _
  let n := b.note v
  let k := v.place.readG g
  let j x := n.play (lower s * k) x - c * n.play k x
  have cc l := n.continuous_play (continuous_const (y:=l)) continuous_id'
  rw [← (b.print g h).pitch_const_mul,← sub_eq_zero, ← (b.print _ h).pitch_sub
      ((b.print g h).const_mul c)]
  let τ : t.J v →+ Ade L :=
    { toFun := fun y => h⁻¹.val * t.send v y
      map_zero' := by simp
      map_add' := fun _ _ => by rw [map_add,mul_add] }
  have e x y : h.val * (x + τ y) = h.val * x + t.send v y := by
    simp [τ,mul_add]
  refine ((b.print _ h).sub ((b.print g h).const_mul c)).mute_pitch (j:=j) a τ
    (continuous_const.mul (t.continuous_send v))
    (z:=fun x => t.ear v (h.val*x))
    ((t.continuous_ear v).comp (continuous_const.mul continuous_id'))
    (fun x y => by rw [e,map_add,ear_send])
    ((cc _).sub (continuous_const.mul (cc _)))
    ((n.integrable _).sub ((n.integrable _).const_mul _)) ?_ ?_
  · let u := Ade.diag a * h⁻¹.val
    have m y : Ade.diag a * τ y = t.send v (y * t.ear v u) := by
      change _ * (_ * t.send v y) = _
      rw [← mul_assoc,mul_comm,t.send_mul]
    have cval : c = v.ψ (s * (- (det k : v.F) * t.q v (t.ear v u))) := by
      unfold c k
      rw [q_ear,det_map,map_mul v.place.read,map_neg]
      rfl
    simp_rw [m,j,cval]
    exact n.zero_lower ..
  · intro x
    refine ⟨b.rest v g (h.val * x), fun y => ?_⟩
    have f := b.factor g v 0 (h.val * x) y
    rw [map_zero,lower_zero,lower_zero,one_mul,one_mul] at f
    unfold lull
    rw [e,b.factor,f,mul_left_comm c, ← mul_sub]

end Baton
end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT
