module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Issuing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports

/-!
# Filling a trim

If a salable cut loses negligible residual cost to another, it loses
negligible length to the latter augmented by a one-window shift.
Thus a trim covers a payer price modulo a more expensive payer price
at arbitrary height, iterating that step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

section

variable {X : Battery M} {U V : h.Cuts X} {u v : ∀ i, (p i).Cut (X i)}

lemma Pledged.reflect (P : q.Pledged A m) (z : q.Setup)
    (f : h.Shows s.U U u) (g : h.Shows s.U V v)
    (le : ∀ᶠ i in s.U.f, u i ≤ v i) : ∀ᶠ i in s.U.f, U i ≤ V i := by
  filter_upwards [P.pair z f g, le, (q.coin A).pos] with i e hi pos
  rw [gap_eq_zero.mpr hi, zero_div, div_eq_zero_iff] at e
  exact gap_eq_zero.mp (e.resolve_right pos.ne')

private lemma diff {L : Type*} [Lattice L] [Ranked L] (a b c : L) (le : c ≤ a) :
    gap a (b ⊔ c) = gap a b - gap c b := by
  rw [gap_eq, gap_eq, gap_eq, sup_comm b c, ← sup_assoc, sup_eq_left.mpr le]
  ring

private lemma defect {i : I} (a b : (p i).Cut (X i)) :
    len _ (a.defect b) = gap a b := by
  have t := (len _).sb_push_add b.proj a
  rw [Sb.ker_proj] at t
  exact eq_sub_of_add_eq t

private lemma cash_defect (i : I) (a b : (p i).Cut (X i)) (m : I → Marker) (z : q.Setup) :
    q.W * ((q.lamps i).ν (a.defect b) / s.unit m i) =
      (gap a b - gap (((p i).τ.app _).push a) b) / (q.annual.cash m).unit i := by
  have e : (q.lamps i).ν (a.defect b) =
      q.candle i * (gap a b - gap (((p i).τ.app _).push a) b) := by
    rw [← defect, ← defect]
    exact Pillar.blur_defect (q.lamps i) a b
  rw [e, z.cash, div_mul_eq_div_div, div_inv_eq_mul, div_div_eq_mul_div]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma Pledged.refill (P : q.Pledged A m) (z : q.Setup)
    (f : h.Shows s.U U u) (g : h.Shows s.U V v)
    (tiny : Tendsto (fun i => (q.lamps i).ν ((u i).defect (v i)) / s.unit m i) s.U.f (𝓝 0)) :
    (q.coin A).Light U (fun i => V i ⊔ pushW h U i) := by
  have k := tiny.const_mul q.W
  rw [mul_zero] at k
  apply k.congr'
  filter_upwards [P.pair z f g, P.pair z (z.show_pushW f) g] with i e d
  rw [cash_defect i _ _ m z, diff _ _ _ (push_tau_le _ _), sub_div, sub_div, e, d]

end

lemma push_wr {g : Mirror.Gear} {X : g.N} (t : ℝ) (A : g.c.Cut X) (F : g.N) :
    (tau t _).push (g.c.wr A F) = g.c.wr ((tau t _).push A) F :=
  (g.g.shift_rect ..).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma light_wr {X : Battery M} {U V : h.Cuts X} {F : Battery M}
    (e : (q.coin A).Light U V) (hf : q.Single F) :
    (q.coin A).Light (fun i => (h i).c.wr (U i) (F i)) (fun i => (h i).c.wr (V i) (F i)) := by
  refine Budget.payEq e ?_
  filter_upwards [hf] with i hi
  simpa only [hi, mul_one] using! ((h.gears i).c.gap_wr (U i) (V i) (F i)).symm


variable {F : Battery M} {V : h.Cuts (cell B F)}

abbrev pad (q : Calendar s h O H S T J) (j : H) (B : I → Tokens) (c : O.Fee)
    {F : Battery M} (V : h.Cuts (cell B F)) :=
  fun i => V i ⊔ q.box j B c F i

namespace Bid
variable (D : q.Bid j B) (z : q.Setup) (hb : O.Valid b) (hf : q.Single F)
include D z hb hf

set_option backward.isDefEq.respectTransparency.types false in
lemma pushBox :
    (q.coin B).Light (pushW h (q.box j B b F)) (q.box j B (addC b q.W) F) := by
  have e : pushW h (q.box j B b F) =
      fun i => (h i).c.wr (pushW h (q.price j B b) i) (F i) :=
    funext fun i => push_wr (g := h.gears i) ..
  rw [e]
  exact light_wr (D.killW z hb) hf

set_option backward.isDefEq.respectTransparency.types false in
lemma pushPad :
    (q.coin B).Light (pushW h (q.pad j B b V)) (q.pad j B (addC b q.W) V) := by
  have e : pushW h (q.pad j B b V) =
      fun i => pushW h V i ⊔ pushW h (q.box j B b F) i :=
    funext fun _ => Mor.push_sup ..
  rw [e]
  exact Cash.Light.sup (Cash.light_of_le (.of_forall fun _ => push_tau_le ..))
    (D.pushBox z hb hf)

set_option backward.isDefEq.respectTransparency.types false in
lemma refill (one : (q.coin B).Light (q.box j B b F)
      (fun i => V i ⊔ pushW h (q.box j B b F) i)) {w : ℝ} (hw : 0 ≤ w) :
    (q.coin B).Light (q.box j B b F) (q.pad j B (addC b w) V) := by
  have hb' (n : ℕ) := hb.shift z.sound (mul_nonneg (Nat.cast_nonneg n) z.window.le)
  have aux (n : ℕ) :
      (q.coin B).Light (q.box j B b F) (q.pad j B (addC b (n*q.W)) V) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, Orchard.addC_zero]
      exact Cash.light_of_le (.of_forall fun _ => le_sup_right)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Orchard.addC_add]
      refine one.trans (Cash.Light.sup_left (Cash.light_of_le (.of_forall fun _ => le_sup_left)) ?_)
      exact (ih.push (fun i => tau (h i).width _)).trans (D.pushPad z (hb' n) hf)
  obtain ⟨n, hn⟩ := exists_nat_gt (w / q.W)
  have le := Orchard.addC_mono (le_refl b) ((div_le_iff₀ z.window).mp hn.le)
  exact (aux n).trans ((Cash.Light.refl V).sup
    (D.anti_box z (hb.shift z.sound hw) (hb' n) le hf))

end Bid
end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
