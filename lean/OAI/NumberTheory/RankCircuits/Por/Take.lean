/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Spark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

structure Take (F : Cab z) (ξ ε : ℝˢ) : Prop extends Span F ξ ε where
  narrow : ξ ≺ 1
  bright : Bright z
  pulse : F.Pulse
  tone : F.Tone ξ ε
  spark : Oath.Spark F ξ ε

open Filter

theorem Oath.take [SQ.Passage] [SQ.PassagePlus] (o : Oath F) :
    ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, Take F ξ ε := by
  have ok : ∀ᶠ x in Slow, Step x := by
    filter_upwards [slow_lt (QS 1000) (by trop),slow_pos,slow_tiny] with x _ _ _
    trop
  filter_upwards [ok,slow_tiny,o.spark] with ξ p n k
  filter_upwards [ok,o.lit.tone n,k] with ε e y s
  exact ⟨⟨p,e⟩,n,o.bright,o.pulse,y,s⟩

namespace Take
variable (t : Take F ξ ε)
  {a : Slot} {x y : ℝˢ} {u v : ℝ}

include t

lemma stage (g : r.prime ∉ z.E.bad) (w : r.Well ξ) : Stage F ξ ε r :=
  ⟨t.toSpan,t.bright,g,w.zone t.narrow,w.2.2⟩

lemma treble (ha : Sector ξ ε a) : Treble ξ a := by trop [t.e,t.xi]


lemma chord (ha : Sector ξ ε a) (hx : HasSt x u) (hy : HasSt y v) :
    HasSt ((t.wave a x).nd (t.wave a y) ^ 2) (2*(u-v)^2) := by
  rw [t.dart,t.dart,sq_scale _ _ t.e.1]
  exact t.tone.dart_sq (t.treble ha) hx hy

lemma tail (ha : Sector ξ ε a) (hx : HasSt x u) (hy : HasSt y v) (k : ℝ) :
    HasSt ((t.wave a x).ntail (t.wave a y) (z.main.G.ofReal k))
      (Normal.tail (Real.sqrt 2 * |u-v|) k) := by
  rw [t.dart,t.dart]
  rw [← Scale.res_std,tail_scale _ _ t.e.1 _ (by trop [t.e])]
  exact t.tone.dart_tail (t.treble ha) hx hy (.of_std k)

variable (S : Stage F ξ ε r)

lemma cruise : S.Cruise (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg _,t.pulse,?_⟩
  intro i a x ha l
  have h := t.chord (S.sector ha) (has_sts l) HasSt.zero
  rw [t.wave_zero (S.sector ha),sub_zero] at h
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact AlmostEq.le h


lemma slope (l : x ≼ 1) : HasSt (Oath.lower (x*ε)/ε^2) (2*(sts x)^2) := by
  have e : Oath.lower (x*ε)/ε^2 = 2*x^2 - 4*|x|^3*ε := by
    unfold Oath.lower
    rw [abs_mul,abs_of_pos t.e.1,div_eq_iff (pow_ne_zero _ t.e.1.ne')]
    ring
  rw [e]
  apply AlmostEq.trans _ (HasSt.mul (.ofNat 2) ((has_sts l).pow 2))
  trop only [l,t.tone.tiny]

theorem rect_pace {w h} (W : Size w ε) (H : Size h ε) (i : ℤ) (l : x ≼ 1) :
    (S.rect W H).pace (Token.tap i x l) = 2*(sts x)^2 := by
  have q := t.cruise S
  apply le_antisymm
  · simpa only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using q.rect_pace l i W H
  obtain ⟨a',ha,f,_⟩ := S.fitting W H i
  have k : Oath.Eligible z r ε⁻¹ ξ i w h (x*ε) a' := by
    refine ⟨⟨by trop only [S.zone],S.zone.2⟩,by trop only [S.arc],
      by trop only [W,t.e],by trop only [H,t.e],by trop only [l,t.e],
      ⟨ha.1,ha.2.1,by trop only [ha,t.e]⟩,f⟩
  apply ((t.slope l).le (q.pointer_st l i W H ha f)).mpr
  have g : Oath.lower (x*ε) ≤ₐ[ε⁻¹] (pointer F (r.pane w h) a' (x*ε)).val :=
    t.spark _ S.good i _ _ _ _ _ _ k

  rw [div_eq_mul_inv,div_eq_mul_inv]
  have j := g.mul_right_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (by trop only)
  trop only [j]
