module

public import OAI.NumberTheory.ShaFiniteness.Activation.Eye
import OAI.NumberTheory.ShaFiniteness.Activation.BlockCRT

/-!
# Projecting traces and specializing units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Board.Eye
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : P.Eye) {A : D.Bop}

theorem trace_bot : e.trace ⊥ = ⊥ := by
  refine (eq_of_len_eq bot_le ?_).symm
  simp [e.len_trace]

omit [W.Sound] in
theorem trace_mono : Monotone e.trace :=
  fun _ _ h => Tower.Sub.cut_mono (P.red_mono e.v h) ..

theorem map_trace_projector (a : e.Valid A) (p : A * A = A)
    {X} (hx : (P.act A).Stable X) :
    (e.see A).map (e.trace X) = e.trace ((P.act A).map X) := by
  apply (e.map_trace_le a le_rfl).antisymm
  have b : e.Valid (1-A) := .sub .one a
  have hz : (P.act (1-A)).map ((P.act A).map X) ≤ ⊥ := by
    rw [← Hom.mul_map, ← P.act_mul b.rat a.rat, sub_mul, p]
    simp
  have h := e.map_trace_le b hz
  rw [e.trace_bot, e.see_sub .one a, e.see_one] at h
  intro y hy
  have : (1-e.see A) y = 0 := h (Hom.mem_map.mpr ⟨_,hy,rfl⟩)
  rw [Hom.sub_apply, Hom.one_apply, sub_eq_zero] at this
  exact Hom.mem_map.mpr ⟨y, e.trace_mono hx hy, this.symm⟩

theorem range_projector (a : e.Valid A) (p : A * A = A) :
    (e.see A).range = e.trace (P.act A).range := by
  have h := e.map_trace_projector a p (X := ⊤) le_top
  rwa [e.trace_top] at h

omit [W.Sound] in
theorem see_bijective_of_left_inverse {f : e.bar ⟶ₒ e.bar}
    (h : f * e.see A = 1) : Function.Bijective (e.see A) := by
  have hi : Function.LeftInverse f (e.see A) :=
    fun x => by rw [← Hom.mul_apply, h, Hom.one_apply]
  exact ⟨hi.injective, Hom.range_eq_top.mp
    (eq_of_len_eq le_top (Hom.len_map_of_injective hi.injective ⊤))⟩

theorem see_bijective (a : e.Valid A) {B : D.Bop} (b : B.Local e.v.2)
    (s : B.Safe e.safe) (h : B * A = 1) : Function.Bijective (e.see A) := by
  obtain ⟨C,c,hc,_⟩ := b.approx s e.precision_nn
  apply e.see_bijective_of_left_inverse (f := e.see C)
  rw [← e.see_mul c a, ← e.see_one]
  symm
  apply e.see_congr .one (c.mul a)
  rw [← h, ← sub_mul]
  exact hc.mul_right a.integral

end OAI.NumberTheory.ShaFiniteness.Board.Eye
