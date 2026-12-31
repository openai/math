module

public import OAI.NumberTheory.Langlands.UFrame.Jar
import OAI.NumberTheory.Langlands.Wires.Loss
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Analysis.Real.Sqrt

/-!
# Clearing at one width

For an arrow of wire windows in the step, precompose with periods to make
the composite lift. Represent the arrow by a roof. At a component, with
left-leg colength c, pay for a depth t ≥ √c with through-summand loss in
rank at most t. A period followed by projection off that loss fits, so lift along
that leg (using a wider window on the source wire to cover the width of
the roof). Hence in the step we factor the period itself on that window.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open Depths Filter
open scoped Ac Topology

section
variable {N C : Ac.{0}} [Abel C] [Measured C] [Depths C]
variable (W : Wires N C) [W.Rich] {X : N} {d e : ℝ}

private lemma fits (S : Sb (W.eval d X)) (p : Mor (W.eval d X) (W.eval d X))
    (t : ℝ) (ht : √(len C S.quot) ≤ t) (hp : p.range = D t (W.eval d X)) :
    ∃ z : Mor (W.eval d X) (W.eval d X), z.range ≤ S ∧ (len C).rk (p - z) ≤ max d 0 * t := by
  have c := (len C).sb_add_quot S
  rcases ((len C).nonneg S.quot).eq_or_lt with h|h
  · have top : S = ⊤ := (len_faithful C).sb_eq le_top (by rw [Length.sb_top]; linarith)
    exact ⟨p, by rw [top]; exact le_top,
      by simpa using mul_nonneg (le_max_right d 0) ((Real.sqrt_nonneg _).trans ht)⟩
  have hd : 0 < d := by
    by_contra! h'
    rw [W.len_eval, max_eq_right h', zero_mul] at c
    linarith [(len C).sb_nonneg S]
  have pos : 0 < t := (Real.sqrt_pos.2 h).trans_le ht
  obtain ⟨Y,-,cost,u,⟨v,hu⟩,fits⟩ := W.loss S hd pos
  refine ⟨p ≫ₐ W.coeff v d ≫ₐ W.coeff u d, ?_, ?_⟩
  · rw [Mor.range_seq, hp, Mor.seq_push]
    exact le_trans ((W.coeff u d).push_mono (push_D_le ..)) fits
  let U := W.coeff u d
  let V := W.coeff v d
  have e : U ≫ₐ V = aid _ := congrArg (W.win d).map hu
  have key : (len C).rk (aid _ - V ≫ₐ U) ≤ max d 0 * t := by
    have h₁ := (len C).rk_add_le_of_seq_zero (f := U) (g := aid _ - V ≫ₐ U)
      (by rw [Mor.seq_sub, ← Mor.seq_assoc,e]; simp)
    have h₂ := (len C).rk_seq_le_left U V
    rw [e,Length.rk_aid,W.len_eval] at h₂
    rw [W.len_eval] at h₁
    have h₃ : W.rank X - W.rank Y ≤ t :=
      le_of_mul_le_mul_left (cost.trans (((Real.mul_self_sqrt h.le).ge).trans
        (mul_self_le_mul_self (Real.sqrt_nonneg _) ht))) pos
    linarith [mul_le_mul_of_nonneg_left h₃ (le_max_right d 0)]
  simpa only [Mor.seq_sub, Mor.seq_aid] using ((len C).rk_seq_le_right p _).trans key

private lemma payment {A} (r : Mor A (W.eval d X))
    (p : Mor (W.eval d X) (W.eval d X))
    (t : ℝ) (ht : √(len C r.range.quot) ≤ t) (hp : p.range = D t (W.eval d X))
    (le : d ≤ e) (h : Killed e A) :
    ∃ f : Mor (W.eval e X) A, (len C).rk (W.down le X ≫ₐ p - f ≫ₐ r) ≤ max d 0 * t := by
  obtain ⟨z,hz,cost⟩ := fits W r.range p t ht hp
  obtain ⟨f,hf⟩ := W.projective h r.factor_epic (W.down le X ≫ₐ r.range.lift z hz)
  have eq : f ≫ₐ r = W.down le X ≫ₐ z := by
    rw [← r.factor_incl, ← Mor.seq_assoc, hf, Mor.seq_assoc, Sb.lift_incl]
  exact ⟨f, by rw [eq, ← Mor.seq_sub]; exact ((len C).rk_seq_le_right ..).trans cost⟩

end

variable [Serre.Available.{0}] [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

local notation "WW" => U.jarW P
local notation "J" => U.jar P
local notation "L" => len (ULPlan.cat (U.jar P))

theorem jar_clear_cut {d e : ℝ} (h : d ≤ e) (X Y : U.Spool P) (A : (J).cat)
    (q : ∀ i, Mor ((P i).W.eval e (U.pass P i X)) (A.rep i))
    (r : ∀ i, Mor (A.rep i) ((P i).W.eval d (U.pass P i Y))) :
    ∃ a, (WW).down h X ≫ₐ (WW).coeff (U.jarMat P X Y a) d =
      (J).map _ A q ≫ₐ (J).map _ _ r := by
  choose a ha using fun i => (P i).W.lift ((P i).W.cutSrc h (q i ≫ₐ r i) ((P i).W.killed_eval ..))
  refine ⟨a, ?_⟩
  rw [coeff_jarMat, jarW_down, ← ULPlan.map_seq, ← ULPlan.map_seq]
  apply ULPlan.map_congr
  intro i
  rw [ha, Wires.down_cutSrc]

private theorem unit (d : ℝ) (X : U.Spool P)
    (a : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i X))
    (t : I → ℝ) (ht : Tendsto t U.f (𝓝 0))
    (ha : ∀ i, ((P i).W.coeff (a i) d).range = D (t i) _) :
    ((WW).coeff (U.jarMat P X X a) d).IsIso := by
  suffices h : (L).rk ((WW).coeff (U.jarMat P X X a) d) = L ((WW).eval d X) from
    (len_faithful _).isIso_iff.mpr ⟨h,h⟩
  have hg : Tendsto (fun i => max (min (t i) d) 0) U.f (𝓝 0) := by
    simpa only [max_eq_right (min_le_left _ d)] using
      (ht.min (tendsto_const_nhds (x := d))).max (tendsto_const_nhds (x := 0))
  have hi := (U.jar_transfers P ((WW).eval d X)).sub (hg.mul (U.tendsto_jarW_rank P X))
  rw [zero_mul, sub_zero] at hi
  rw [coeff_jarMat]
  apply tendsto_nhds_unique ((U.jar_transfers P).rk _ _ _)
  refine hi.congr fun i => ?_
  rw [← (P i).W.h_eval, Length.rk, ha]
  exact ((len _).sb_D ((P i).W.eval d (U.pass P i X)) (t i)).symm

public theorem jar_paid_width {d : ℝ} (X Y : U.Spool P)
    (f : Mor ((WW).eval d X) ((WW).eval d Y))
    (p : ∀ i, ℝ → (P i).W.Mat (U.pass P i X) (U.pass P i X))
    (hp : ∀ i t, ((P i).W.coeff (p i t) d).range = D t _)
    (η : I → ℝ) (hη : Tendsto η U.f (𝓝 0)) :
    ∃ (t : I → ℝ), ∃ b,
      (∀ i, η i ≤ t i) ∧
      ((WW).coeff (U.jarMat P X X fun i => p i (t i)) d).IsIso ∧
      (WW).coeff (U.jarMat P X X fun i => p i (t i)) d ≫ₐ f =
        (WW).coeff (U.jarMat P X Y b) d := by
  obtain ⟨A,r,s,hr,eq⟩ := (J).roof f
  let dmin := fun i => √(len _ (r i).range.quot)
  have cm : Tendsto dmin U.f (𝓝 0) := by
    have hc := ((U.jar_transfers P ((WW).eval d X)).sub
      ((U.jar_transfers P).rk A ((WW).eval d X) r)).sqrt
    rw [Length.rk_epic _ hr.epic, sub_self, Real.sqrt_zero] at hc
    exact hc.congr fun i => congrArg Real.sqrt <|
      sub_eq_iff_eq_add'.mpr ((len _).sb_add_quot (r i).range).symm
  let t := fun i => max (dmin i) (η i)
  have ct : Tendsto t U.f (𝓝 0) := by simpa using cm.max hη
  let c := fun i => (P i).W.coeff (p i (t i)) d
  obtain ⟨e',_,hA⟩ := (U.jar_ok P _).mp ((J).ok_rep A)
  let e := max d e'
  have le : d ≤ e := le_max_left ..
  have h : ∀ᶠ i in U.f, ∃ q : Mor ((P i).W.eval e (U.pass P i X)) (A.rep i),
      (len _).rk ((P i).W.down le (U.pass P i X) ≫ₐ c i - q ≫ₐ r i) ≤ max d 0 * t i :=
    hA.mono fun i hi => payment _ _ _ _ (le_max_left ..) (hp i (t i)) le (hi.1.mono (le_max_right ..))
  obtain ⟨q,hq⟩ := U.eventually_exists.mp h
  obtain ⟨b,hb⟩ := U.jar_clear_cut P le X Y A q s
  refine ⟨t,b,fun _ => le_max_right ..,unit U P d X _ t ct (fun i => hp i (t i)), ?_⟩
  rw [← ((WW).down_epic le X).cancel, ← Mor.seq_assoc, hb, ← eq, ← Mor.seq_assoc]
  congr 1
  rw [coeff_jarMat, jarW_down, ← sub_eq_zero,
    ← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_sub]
  apply (len_faithful _).rk_eq_zero.mp
  apply le_antisymm _ ((L).rk_nonneg _)
  rw [← mul_zero (max d 0)]
  exact le_of_tendsto_of_tendsto ((U.jar_transfers P).rk _ _ _) (ct.const_mul _) hq

public theorem jar_fraction_width {d : ℝ} (X Y : U.Spool P)
    (f : Mor ((WW).eval d X) ((WW).eval d Y)) :
    ∃ a b,
      ((WW).coeff (U.jarMat P X X a) d).IsIso ∧
      (WW).coeff (U.jarMat P X X a) d ≫ₐ f = (WW).coeff (U.jarMat P X Y b) d := by
  choose p hp using fun i => (P i).W.exists_period (U.pass P i X)
  obtain ⟨_,_,_,h⟩ := U.jar_paid_width P X Y f p (fun i t => (hp i t).range d) _ tendsto_const_nhds
  exact ⟨_,_,h⟩

end OAI.NumberTheory.Langlands.UFrame
