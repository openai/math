module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Liquid
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame.Pockets
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Timeline
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Spans
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Trimming prefixes produces fruitful layers -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

open Fock

variable {E : Ac.{0}} [Abel E] {T : E} {J : Type} [Fintype J] {b : Reed E}

structure Peep (b : Reed E) (g : E → ℝ) : Prop where
  adds : Adds g
  bound (X) : |g X| ≤ b.mass X

lemma Peep.dishes {g} (p : Peep b g) {X Y : E} (f : Mor X Y) :
    |g Y| ≤ |g X| + (b.mass f.ker.obj + b.mass f.range.quot) := by
  have a := p.adds f.short_factor
  have c := p.adds f.range.short
  rw [abs_le]; constructor <;>
    linarith [abs_le.mp (p.bound f.ker.obj), abs_le.mp (p.bound f.range.quot), abs_le.mp (show |g X| ≤ _ from le_rfl)]

lemma harvest {F : Frame T J} (v : F.Valid) {read : Label J → E → ℝ} {gain cost : ℝ}
    (liq : ∀ N : ℝ, 128 ≤ N → Nonempty (Liquid b T N))
    (lo : ∀ {X Y : E} (f : Mor X Y), b.lo 16 f.ker.obj → b.lo 16 Y → b.lo 16 X)
    (rd : ∀ l, Peep b (read l))
    (V : Label J → E) (a : Label J → ℝ)
    (recp : ∀ [LinearOrder J] l, Receipt (F.flag (Set.Iio l)) (F.flag (Set.Iic l)) (V l))
    (vl : ∀ l, b.lo 16 (V l))
    (vs : ∀ l, b.Soft (V l) (a l))
    (budget : 128 * ((∑ l, b.bill (V l)) - b.bill T + 3 * (∑ l, a l)) ≤ cost)
    (score : gain + cost ≤ ∑ l, |read l (V l)|) :
    Fruit b F read gain cost := by
  intro _ N hn
  obtain ⟨liq⟩ := liq N hn
  obtain ⟨w,dw⟩ := liq.drop
  have wb : w ⊥ = ⊥ := bot_unique (dw.within _)
  obtain ⟨P,vp,left,right,src⟩ := byCuts (w ∘ F.flag) (dw.mono.comp v.flag_mono)
    (by simp [Frame.flag,wb]) (by simp [Frame.flag,dw.all])
  have ll (l) : P.span (Set.Iio l) ≤ F.flag (Set.Iio l) := (left l).le.trans (dw.within _)
  have rr (l) : P.span (Set.Iic l) ≤ F.flag (Set.Iic l) := (right l).le.trans (dw.within _)
  let x l := 128 * (b.bill (V l) - b.bill (P.obj l) + 3*a l)
  have budget' : ∑ l, x l ≤ cost := by
    unfold x
    rwa [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
         sum_adds vp b.adds, ← Finset.mul_sum]
  have step (l) :
      b.lo 16 (P.obj l) ∧ b.Soft (P.obj l) (x l) ∧
      N*b.r (P.cut l (F.flag (Set.Iio l))).obj ≤ x l ∧
      |read l (V l)| ≤ |read l (P.obj l)| + x l := by
    obtain ⟨f,e⟩ := (recp l).grade vp l (ll l) (rr l)
    rw [←e]
    have fl : b.lo (-N) f.ker.obj := by rw [e]; exact dw.strip vp l _ (left l)
    obtain ⟨z,s⟩ := (vs l).pull hn f fl
    refine ⟨lo f (b.ok.lo_mono fl (by linarith only [hn])) (vl l), s, ?_, ?_⟩ <;>
      unfold x <;>
      linarith only [z,s.nn,(rd l).dishes f,b.nn f.ker.obj,b.nn f.range.quot,
        mul_nonneg (show 0 ≤ N by linarith) (b.r.nonneg f.ker.obj)]
  refine ⟨P, ⟨?_,fun l => (step l).1,⟨x,fun l => (step l).2.1,budget'⟩,?_⟩, vp,
    fun e ce => ⟨vp,rr,?_⟩⟩
  · intro l
    exact b.ok.hi_epi (vp.epic l) (by rw [src]; exact dw.hi _)
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun l _ => (step l).2.2.2)
    rw [Finset.sum_add_distrib] at h
    linarith only [score,h,budget']
  · apply le_of_mul_le_mul_left _ (show 0 < N by linarith)
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun l _ => (step l).2.2.1).trans (budget'.trans ce)

lemma Torch.rank {L : Type} [Fintype L] [LinearOrder L] {P : Layers T L}
    {read gain cost N}
    (v : P.Valid) (h : Torch b P.obj read N gain cost)
    (rd : ∀ l, Peep b (read l)) : gain ≤ 49*b.r T + 2*cost := by
  obtain ⟨a,s,c⟩ := h.soft
  have r := sum_adds v (d := b.r) (fun _ _ _ _ _ w => b.r.add w)
  refine h.score.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left c (by norm_num))))
  rw [←r,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  have i := ((rd l).bound _).trans (s l).mass
  unfold Reed.bill at i
  linarith only [i,b.ok.lo_deg (h.lo l)]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
