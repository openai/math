/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Meter
public import OAI.NumberTheory.RankCircuits.Por.March

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

/-- Conditions used together to derive motion tables. -/
structure Oath (F : Cab z) : Prop where
  bright : Bright z
  pulse : F.Pulse
  lit : F.Lit

namespace Oath

variable (o : Oath F)
include o

lemma cruise_one (S : Stage F ξ 1 r) : S.Cruise (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg _,o.pulse,?_⟩
  intro i a x ha l
  have k := o.lit.pas.speed (S.sound ha) l (show (0:ℝˢ) ≼ 1 by trop)
  rw [F.dart_zero (S.live ha),sub_zero] at k
  simp only [S.dart,Span.cold,mul_one,inv_one,Flag.scale_one]
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have s : HasSt (2*x^2) (2*(sts x)^2) := HasSt.mul (.ofNat _) ((has_sts l).pow 2)
  rtrop only [k,s]



/-- Internal library of candidate slots; whisks the escalation. -/
@[internal] def pitches (p : ℝˢ) (j : ℕˢ) : ℝˢ :=
  ★(p ^ ((Denumerable.eqv ℤ).symm j))

@[internal] def voice (a b t : ℝˢ) : Slot :=
  ★(Function.invFun (fun s : Stamp => (s.a,s.b,s.t)) (a,b,t))

def play (r : Grove) (j : HFin horizonN) : Slot :=
  let w := pitches r.p.num (hval j)
  voice (r.a*w) (r.b*w) (r.a*r.ell*w)

omit o [PlaceAPI] in
lemma voice_slot (s : Slot) : voice s.a s.b s.t = s := by
  unfold voice; standardize
  apply Function.leftInverse_invFun
  intro a b h
  simp only [Prod.mk.injEq] at h
  ext <;> tauto

lemma large (S : Stage F 1 1 r)
    {w h x c ω : ℝˢ} (W : Size w 1) (H : Size h 1) (l : x ≼ 1) (k : c ≼ 1)
    (p : 0 < ω) (hi : 1 ≺ ω)
    {i a} (ha : r.Tag 1 i a) (f : (r.pane w h).Fits z.main a) :
    c ≤ₐ[2] (pointer F (r.pane w h) a x).val ∨
      ∃ j, let s := play r j; s.ell = r.ell ∧ ω⁻¹ ≤ s.a ∧ s.a ≤ ω ∧ s.t = s.a*s.ell ∧
        (probe F (r.pane w h) s x).val ≤ₐ[2] c := by
  refine or_iff_not_imp_right.mpr fun n => ?_
  have B : Size (r.a*r.ell) 1 := by trop only [S.well]
  choose s hs thick using (fun j => S.zone.slot (-j) (r.size B j))
  have q := o.cruise_one S
  have t := q.pointer_st l i W H ha f
  simp only [mul_one,one_pow,div_one] at t
  refine ((has_sts k).le t).mp ?_
  refine q.escalate l i W H (show Size (r.a*r.ell*r.p.log) 1 by trop only [B,r.log]) hs ?_ ?_
  · intro j; rw [thick]; unfold Grove.zoom; ring
  intro j
  by_contra! lt
  have ell := (hs j).ell
  have a' := S.sector (hs j)
  obtain ⟨d,e⟩ : ∃ d, play r d = s j := by
    obtain ⟨d,e⟩ : ∃ d : HFin horizonN, pitches r.p.num (hval d) = r.p.num ^ (-j) := by
      generalize r.p.num = v
      have g := horizonN_gt (Denumerable.eqv ℤ (-j))
      unfold pitches
      standardize with g
      exact ⟨⟨_,g⟩,by simp⟩
    refine ⟨d,?_⟩
    simp only [play,e]
    erw [← (hs j).1,← (hs j).2.1]
    have t := thick j
    unfold Grove.zoom at t
    rw [← t]; exact voice_slot _
  apply n
  refine ⟨d, ?_⟩
  dsimp only; rw [e]
  refine ⟨ell,by trop only [a',p,hi],by trop only [a',p,hi],?_,?_⟩
  · rw [thick,ell,(hs j).1]; unfold Grove.zoom; ring
  · have m := q.probe_st l (-j) W H (hs j)
    simp only [mul_one,one_pow,div_one] at m
    exact (m.le (has_sts k)).mp lt.le
