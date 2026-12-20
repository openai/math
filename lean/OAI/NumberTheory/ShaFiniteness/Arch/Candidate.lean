module

public import OAI.NumberTheory.ShaFiniteness.Arch.Exchange
public import OAI.NumberTheory.ShaFiniteness.Arch.Readdress
public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

/-!
# Competing flags and symmetries

A competitor can be moved at no loss to avoid the actual marker word
and workshop port. Thus we do not pre-assign a supply of test factors,
and we shall employ a variational descent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable [FlagTheory.{1}]

variable {D : Script} {S : Square D}

namespace Tape

variable {t : Tape S} [t.Valid] {x : F t.Cut}

lemma spread_nonneg (h : ∀ r, t.Small (cut x r)) : 0 ≤ spread t.ht x := by
  rw [spread_eq_integral t.ht_top]
  exact MeasureTheory.integral_nonneg fun r => (h r).ht_nonneg

lemma spread_warp_le {f : D.R} (hf : f.Good D.n) (hc : f.cost D.n = 0)
    (hb : Function.Bijective (t.act f)) (hx : Simple x)
    (h : ∀ r, t.Small (cut x r)) :
    spread t.ht (warp (t.act f) x) ≤ spread t.ht x := by
  rw [spread_eq_integral t.ht_top, spread_eq_integral t.ht_top]
  refine MeasureTheory.integral_mono ((hx.warp _).integrable t.ht_bot t.ht_top)
    (hx.integrable t.ht_bot t.ht_top) ?_
  intro r
  dsimp
  rw [cut_warp hb]
  simpa [hc] using t.ht_map_le hf (h r)

end Tape

namespace Arch

open Param

variable {A : NSA.Obj.{0}}

section

variable (t : Tape S) (m : Meter (F t.Cut)) (p : HP D.S A)

/-- A competitor for the variational problem. -/
structure Candidate (x : F t.Cut) : Prop where
  simple : Simple x
  cap : InCap (-C0) C0 x
  recipe : ∃ I : Finset ℕ, ∀ r, t.Recipe m I (cut x r)
  spare : ∃ (B : NSA.Obj.{0}) (u : HP D.S B), SmallPort B D.n ∧
    ∀ q : HP D.S A, hpOrth q u → hpOrth q p ∧ ∀ r, t.Fresh q (cut x r)

/-- Symmetries of a comparator. -/
structure Symmetric (J : Set ℕ) (X : F t.Cut) : Prop where
  gate ⦃g : Gate⦄ : g.On Jᶜ → ∀ r, t.Stable (Op.gate g) (cut X r)
  pure ⦃f : D.R⦄ : f.Good D.n → f.cost D.n ≤ 0 → f.Pure →
    ∀ r, t.Stable f (cut X r)

/-- A competitor avoiding designated bits and port. -/
structure Clean (T : Finset ℕ) (x : F t.Cut) : Prop extends Candidate t m p x where
  avoids : ∃ I : Finset ℕ, Disjoint I T ∧ ∀ r, t.Recipe m I (cut x r)
  fresh (r) : t.Fresh p (cut x r)

end

variable {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {p : HP D.S A}
    {x X : F t.Cut}

lemma Candidate.small (h : Candidate t m p x) (hm : t.Calibrated m) (r) :
    t.Small (cut x r) := (h.recipe.choose_spec r).small hm

/-- Move a competitor away from the actual port. -/
lemma Candidate.freshen [HIdx A] (h : Candidate t m p x)
    (hm : t.Calibrated m) (hA : SmallPort A D.n) (hs : Room D.S D.n)
    {J} (hX : Symmetric t J X) :
    ∃ y, Candidate t m p y ∧ (∀ r, t.Fresh p (cut y r)) ∧
      dist y X = dist x X ∧ spread t.ht y ≤ spread t.ht x := by
  obtain ⟨B,u,hB,hu⟩ := h.spare
  obtain ⟨q,hq⟩ := hs.fresh hB hA u
  obtain ⟨ho, hf⟩ := hu q hq.symm
  let f : D.R := Op.swap ho.symm
  obtain ⟨I,hI⟩ := h.recipe
  have ha : t.Auto I f := t.auto_swap I ho.symm
  have hc : f.cost D.n = 0 := cost_swap ..
  refine ⟨warp (t.act f) x, ⟨h.simple.warp _, h.cap.warp _, ⟨I, fun r => ?_⟩, ?_⟩, ?_, ?_,
    Tape.spread_warp_le ha.good hc ha.bij h.simple (h.small hm)⟩
  · rw [cut_warp ha.bij]
    exact .map ha (hI r)
  · refine ⟨_, hpPair u q hq, hB.prod hA, ?_⟩
    intro a oa
    have oa₁ : hpOrth a u := by simpa using oa.sub_right hpFst
    have oa₂ : hpOrth a q := by simpa using oa.sub_right hpSnd
    obtain ⟨o',sp⟩ := hu a oa₁
    refine ⟨o', fun r => ?_⟩
    rw [cut_warp ha.bij]
    exact (sp r).map ha.rat (swap_on ho.symm) (o'.pair oa₂ _)
  · intro r
    rw [cut_warp ha.bij]
    exact (hf r).swap ho.symm
  · simpa [warp_eq (hX.pure ha.good hc.le (pure_swap _))] using dist_warp (t.act f) x X

lemma Candidate.clean [HIdx A] (h : Candidate t m p x)
    (hm : t.Calibrated m) (hA : SmallPort A D.n) (hs : Room D.S D.n)
    {J T : Finset ℕ} (hX : Symmetric t J X) (d : Disjoint J T) :
    ∃ z, Clean t m p T z ∧ dist z X = dist x X ∧ spread t.ht z ≤ spread t.ht x := by
  obtain ⟨y,hy,hf,hd,hc⟩ := h.freshen hm hA hs hX
  obtain ⟨I,hI⟩ := hy.recipe
  obtain ⟨g,e,hg,a,he⟩ := Gate.avoid I T d
  let z := warp (t.act (gate g)) y
  have hb := t.act_gate_bijective g
  have ecut (r) : cut z r = t.motion g (cut y r) := cut_warp hb y r
  have recp (r) : t.Recipe m (I.map e.toEmbedding) (cut z r) := by
    rw [ecut, Finset.coe_map]
    exact (hI r).rename hm a
  refine ⟨z, ⟨⟨hy.simple.warp _, hy.cap.warp _, ⟨_,recp⟩, ?_⟩, ⟨_,he,recp⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨B,u,hB,hu⟩ := hy.spare
    exact ⟨B,u,hB,fun q hq => ⟨(hu q hq).1, fun r => by
      rw [ecut]; exact ((hu q hq).2 r).motion _⟩⟩
  · intro r
    rw [ecut]; exact (hf r).motion _
  · simpa [z, hd, warp_eq (hX.gate hg)] using dist_warp (t.act (gate g)) y X
  · exact (Tape.spread_warp_le (good_gate _) (cost_gate ..) hb hy.simple (hy.small hm)).trans hc

def objective (t : Tape S) (c : ℝ) (X x : F t.Cut) :=
  dist x X ^ 2 + spread t.ht x / c

lemma Candidate.near_min [HIdx A] (h : Candidate t m p x)
    (hm : t.Calibrated m) (hA : SmallPort A D.n) (hs : Room D.S D.n)
    {J T : Finset ℕ} (hX : Symmetric t J X) (d : Disjoint J T)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ z, Clean t m p T z ∧ ∀ y, Candidate t m p y →
      objective t c X z ≤ objective t c X y + ε := by
  let s := objective t c X '' {y | Candidate t m p y}
  have hb : BddBelow s := by
    refine ⟨0,?_⟩
    rintro _ ⟨y, hy : Candidate _ _ _ _, rfl⟩
    exact add_nonneg (sq_nonneg _) (div_nonneg (Tape.spread_nonneg (hy.small hm)) hc.le)
  obtain ⟨_,⟨y,hy,rfl⟩,hmin⟩ := exists_lt_of_csInf_lt (s := s) ⟨_,_,h,rfl⟩
    (lt_add_of_pos_right _ hε)
  obtain ⟨z,hz,hd,hc'⟩ := Candidate.clean hy hm hA hs hX d
  refine ⟨z,hz,fun w hw => ?_⟩
  calc
    _ ≤ objective t c X y := by unfold objective; rw [hd]; gcongr
    _ ≤ sInf s + ε := hmin.le
    _ ≤ _ := add_le_add_left (csInf_le hb ⟨_,hw,rfl⟩) _

end Arch
end OAI.NumberTheory.ShaFiniteness
