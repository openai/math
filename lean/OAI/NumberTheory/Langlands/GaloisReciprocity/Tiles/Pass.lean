module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rebate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Passing through a nearly balanced beam

A single beam balanced with negligible errors at the rate scale.
This is used both for station shots and board restrictions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock]
  {S : ∀ [Tick], Static} {X Y : ∀ [Tick], Screen S}
  {b : ∀ [Tick], Beam X Y}
  {w δ : ∀ [Tick], ℝ}
  {A : ∀ [Tick], Alphabet}
  {x y : ∀ [Tick], X.Flag A}

/-- Tame and approximable within the cap. -/
structure Boxed {R : ∀ [Tick], Rack} (x : ∀ [Tick], R.Flag A) : Prop where
  tame : Tame x
  box : ∃ x' : ∀ [Tick], R.Flag A, Hazy x x' ∧ Fits x'

structure Pass (b : ∀ [Tick], Beam X Y) (w δ : ∀ [Tick], ℝ) : Prop where
  bal : Often (Beam.Balanced (fun _ : Unit => b) (fun _ => w) δ)
  err : Negligible rate (glim δ)
  unit : Negligible rate (glim w - 1)

namespace Pass
variable (h : Pass b w δ)
include h

lemma unit_ink : ink w = 1 := by
  rw [← ink_one,ink_eq]
  apply between.subpower.moderate.of_negligible
  rw [glim_one]; exact h.unit

lemma lip (x y : ∀ [Tick], X.Flag A) :
    gap (b.flag x) (b.flag y) ≤ 2 * gap x y := by
  have p : 1 ≤ glim (2*w) := by
    have : 1 < ink (2*w) := by
      rw [show ink (2*w) = ink (w+w) by apply ink_congr; pulse; ring,ink_add,h.unit_ink]
      norm_num
    rw [← ink_one] at this
    rw [← glim_one]
    exact (lt_of_not_ge (fun he => this.not_ge (ink_le he))).le
  have q : glim δ < 1 := h.err.infinitesimal.lt zero_le_one
  rw [two_mul,gap,gap,← ink_add]
  apply ink_le; pulse [p,q,h.bal] with hw hd a
  apply le_of_sq_le_sq _ (by positivity)
  have g := a.toThin.dist_sq_le x y
  rw [Fintype.sum_unique] at g
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (dist (b.flag x) (b.flag y))),
    mul_le_mul_of_nonneg_right hd.le (sq_nonneg (dist x y))]

lemma hazy (hx : Hazy x y) : Hazy (b.flag x) (b.flag y) := by
  apply le_antisymm _ (gap_nonneg ..)
  simpa [show gap x y = 0 from hx] using h.lip x y

lemma tame (hx : Tame x) : Tame (b.flag x) := by
  have e := h.lip x 0
  simp only [Beam.flag_zero,two_mul] at e
  exact (hx.self.add hx.self).of_abs_le ((abs_of_nonneg (gap_nonneg ..)).le.trans (e.trans (le_abs_self _)))

lemma rebate (hx : Tame x) (hy : Tame y) (fx : Fits x) (fy : Fits y) :
    dot (b.flag x) (b.flag y) = dot x y + ink (w * b.rebate x y) := by
  have m := (h.tame hx).mdot (h.tame hy)
  rw [dot_pair, dot_pair]
  rw [dot_pair] at m
  have mw : Moderate base (glim w) :=
    moderate_ink.mp (h.unit_ink ▸ moderate_one)
  have lift := ink_mul mw (moderate_ink.mp m)
  rw [h.unit_ink,one_mul] at lift
  rw [← lift,← ink_add, ink_eq]
  have e : Negligible rate (glim (7*δ*cap*cap)) := by
    simp only [glim_mul,glim_cap]
    exact ((((limited_std 7).moderate.mul_negligible h.err).mul_moderate moderate_self).mul_moderate moderate_self)
  refine between.subpower.moderate.of_negligible (e.mono (leO_of_abs_le ?_))
  unfold Fits at *
  pulse [h.bal,fx,fy] with a fx fy
  have p := zero_le_one.trans cap_ge
  have g := a.pair_sub_rebate p p fx fy
  rw [Fintype.sum_unique, mul_sub,sub_right_comm,sub_sub] at g
  exact g.trans (le_abs_self _)

lemma lift {x' y' : ∀ [Tick], X.Flag A}
    (hx : Tame x) (hy : Tame y)
    (ex : Hazy x x') (ey : Hazy y y') (fx : Fits x') (fy : Fits y') :
    dot (b.flag x) (b.flag y) = dot x y + ink (w * b.rebate x' y') := by
  rw [(h.hazy ex).gsubst_dot₂ (h.hazy ey) (h.tame hx) (h.tame hy),
    ex.gsubst_dot₂ ey hx hy]
  exact h.rebate (ex.symm.tame hx) (ey.symm.tame hy) fx fy

lemma lift_le (hx : Boxed x) (hy : Boxed y) :
    dot x y ≤ dot (b.flag x) (b.flag y) := by
  obtain ⟨_,ex,fx⟩ := hx.box
  obtain ⟨_,ey,fy⟩ := hy.box
  rw [h.lift hx.tame hy.tame ex ey fx fy]
  apply le_add_of_nonneg_right
  apply ink_nonneg
  pulse [h.bal] with a
  exact mul_nonneg (a.nonneg ()) (Beam.rebate_nonneg ..)

lemma power (hx : Boxed x) : dot (b.flag x) (b.flag x) = dot x x := by
  obtain ⟨_,e,f⟩ := hx.box
  rw [h.lift hx.tame hx.tame e e f f]
  simp only [Beam.rebate_self,mul_zero,ink_zero,add_zero]

end Pass

lemma Pass.lift_eq (h : Pass b w δ)
    {den area : ∀ [Tick], ℝ} {f : ∀ [Tick], Fee X}
    (pos : Often (0 < den)) (r : Often (w * den = area))
    (c : Often (f.Charges (fun _ : Unit => b) (fun _ => area)))
    (hx : Tame x) (hy : Tame y)
    (fx : Free den f x) (fy : Free den f y) :
    dot (b.flag x) (b.flag y) = dot x y := by
  apply le_antisymm
  · obtain ⟨x',ex,fx,ε,hε,p⟩ := fx
    obtain ⟨y',ey,fy,ε',hε',p'⟩ := fy
    rw [h.lift hx hy ex ey fx fy]
    apply add_le_of_nonpos_right
    refine le_trans (b := ink (ε+ε+ε'+ε')) (ink_le ?_) ?_
    · unfold Fits at *
      pulse [pos,r,c,fx,fy,p,p'] with dp e c fx fy p p'
      have hp := lt_of_lt_of_le one_pos cap_ge
      have hc := c.rebate_le hp.le hp.le fx fy
      have hp' : (0:EReal) ≤ ↑(2*cap:ℝ) := EReal.coe_nonneg.mpr (by positivity)
      have he := hc.trans (add_le_add (mul_le_mul_of_nonneg_left p hp')
        (mul_le_mul_of_nonneg_left p' hp'))
      rw [Fintype.sum_unique,← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff] at he
      rw [← mul_le_mul_iff_left₀ dp,mul_right_comm,e]
      refine he.trans_eq ?_
      field_simp; ring
    · simp [ink_add,hε,hε']
  · obtain ⟨_,ex,fx,_⟩ := fx
    obtain ⟨_,ey,fy,_⟩ := fy
    exact h.lift_le ⟨hx,_,ex,fx⟩ ⟨hy,_,ey,fy⟩

lemma Serves.free {f : ∀ [Tick], Fee X} {small den : ∀ [Tick], ℝ} {scale : HR}
    (h : Serves scale small f x)
    (rich : Moderate scale rate) (pos : Often (0 < den))
    (r : Negligible scale (glim (small / den))) :
    Free den f x := by
  obtain ⟨_,e,fit,C,m,p⟩ := h
  refine ⟨_,e,fit, C*cap*(small/den), ?_, ?_⟩
  · rw [ink_eq_zero,glim_mul,glim_mul,glim_cap]
    exact (rich.trans between.subpower.moderate).of_negligible
      ((m.mul rich).mul_negligible r)
  · pulse [p,pos] with e hp
    refine e.trans_eq (congrArg _ ?_)
    have := lt_of_lt_of_le one_pos cap_ge
    field_simp

lemma Serves.up {f : ∀ [Tick], Fee X} {small : ∀ [Tick], ℝ} {s t : HR}
    (h : Serves s small f x) (m : Moderate t s) :
    Serves t small f x := by
  obtain ⟨_,e,p,_,m',q⟩ := h
  exact ⟨_,e,p,_,m.trans m',q⟩

variable {B : ∀ [Tick], Alphabet}

lemma fits_flag (h : Fits x) (b : ∀ [Tick], Beam X Y) : Fits (b.flag x) := by
  unfold Fits at *
  pulse [h] with h; exact b.flag_inRange h

lemma fits_run {R : ∀ [Tick], Rack} {x : ∀ [Tick], R.Flag A} (h : Fits x)
    (p : ∀ [Tick], Port A B) : Fits (R.run p x) := by
  unfold Fits at *
  pulse [h] with h; exact R.run_inRange p h

lemma free_run {den : ∀ [Tick], ℝ} {f : ∀ [Tick], Fee X} (h : Free den f x)
    (p : ∀ [Tick], Port A B) : Free den f (X.run p x) := by
  obtain ⟨_,e,g,_,t,c⟩ := h
  refine ⟨_,e.run p,fits_run g p,_,t,?_⟩
  pulse [c] with c; rwa [Fee.toll_run]

lemma Boxed.of_fits {R : ∀ [Tick], Rack} {x : ∀ [Tick], R.Flag A}
    (h : Tame x) (f : Fits x) : Boxed x :=
  ⟨h,x,.refl _,f⟩

lemma cheap_boxed {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
    {x : ∀ [Tick], (L.slot s b).Flag A} (h : Cheap x) : Boxed x := by
  obtain ⟨_,e,g,_⟩ := h.serves
  exact ⟨h.tame,_,e,g⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
