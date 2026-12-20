/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Tighten

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness]
variable {t : Tableau k I}


theorem round {i} {R F : t.Flag i} (f : F.box (12*t.m.v))
    (c : t.m.Mod (k.energy (t.s i) F).val) :
    ∃ T, t.Target i T ∧ T.Nudged F t.η ∧
      t.gain i F R ≤ₐ[t.m.v] t.gain i T R := by
  obtain ⟨T,g,n,e,-⟩ := t.game.round (main i) f
  change t.Flag i at T
  change T.Nudged F t.η at n
  change k.energy (t.s i) T ≤ k.energy (t.s i) F at e
  have bf : F.Fits t.m := ⟨_,by xtrop,f⟩
  have bt : T.Fits t.m := ⟨_,by xtrop,n.box f⟩
  refine ⟨T,⟨g,?_⟩,n,?_⟩
  · xrtrop only [e,c,k.energy_lower (by xtrop) (t.good_m i) bt]
  · have d : (T.nd (t.x i)).val ^ 2 =ₐ[t.m.v] (F.nd (t.x i)).val ^ 2 := by
      have e : (T.nd (t.x i)).val =ₐ[t.m.v] (F.nd (t.x i)).val := by
        xrtrop only [n.nd_step (by xtrop) (by xtrop), T.abs_nd_sub F (t.x i)]
      xtrop +cash only [e,bf.nd (t.x_fits i)]
    unfold gain price
    xrtrop only [d,e]

namespace Tests
variable {F R : t.Flags} (h : t.References R) (test : t.Tests F R)
include h test

omit [Soundness] in
theorem box (i) : (F i).box (12*t.m.v) :=
  ((test i).box (h i).box).mono (by xtrop +cash)

omit [Soundness] in
theorem fits (i) : (F i).Fits t.m :=
  ⟨_,by xtrop,test.box h i⟩

theorem ceiling (i) : t.m.Mod (max (t.gain i (F i) (R i)) 0) := by
  unfold gain
  xtrop only [(h i).price_mod,t.price_size i (test.fits h i),
    k.energy_lower (by xtrop) (t.good_m i) (test.fits h i)]

variable (low : t.m.Mod (min (t.net F R) 0))
include low

theorem cost (i) : t.m.Mod (k.energy (t.s i) (F i)).val := by
  have g := recover_mod' (test.ceiling h) low i
  unfold gain at g
  xtrop only [g,(h i).price_mod,t.price_size i (test.fits h i)]

variable [Tight]

/-- Round any promising test and run a study. Invoice covers this test. -/
theorem probe :
    ∃ s : t.Study, (∀ i, ((s.T i).nd (F i)).val ≺ t.ε) ∧
      t.net F R ≲[t.ε ^ 2] s.invoice := by
  choose T trg n g using fun i =>
    round (R := R i) (test.box h i) (test.cost h low i)
  obtain ⟨s,st⟩ := t.study trg
  have c : t.Checks s.T R := by
    rw [st]; exact fun i => ((n i).trans (test i)).mono (by xtrop +cash)
  have a : t.net F R ≤ₐ[t.m.v] t.net s.T R := by
    rw [st]; unfold net; focus_sum; exact g
  refine ⟨s,?_,by xtrop only [a,s.net_le h c]⟩
  intro i
  rw [st]
  xrtrop only [(n i).nd_step (by xtrop) (by xtrop)]

omit low in
theorem coarse :
    t.net F R ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + 2*t.J + 15*t.H*t.V := by
  by_cases g : t.m.Mod (min (t.net F R) 0)
  · obtain ⟨s,-,le⟩ := test.probe h g
    exact le.trans s.coarse_invoice
  · xtrop only [g]

variable {L : t.Flags} {δ : ℝˢ}
  (ideal : t.Ideal t.ε t.y L)
  (echo : t.Echo k t.m t.ε t.lam t.b δ t.X t.Y t.y L)
  (close : ∀ i, ((F i).nd (L i)).val ≺ t.ε)
include ideal echo close

omit low in
/-- Joint bound as soon as the reward is controlled a priori, and paid
for by stashes in any sharp study. -/
theorem joint (reward : ℝˢ) (size : t.m.Mod (max reward 0))
    (ship : ∀ s : t.Study, s.Sharp δ L →
      ∃ stop, Study.Funded k stop ∧ reward ≲[t.ε ^ 2] s.stash stop) :
    t.net F R + reward ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + (1+4*δ)*t.H*t.V + 2*t.J := by
  by_cases g : t.m.Mod (min (t.net F R) 0)
  · obtain ⟨s,near,le⟩ := test.probe h g
    have sharp : s.Sharp δ L := ⟨ideal,echo, fun i => by
      xrtrop only [(s.T i).nd_triangle (F i) (L i),near i,close i]⟩
    obtain ⟨_,f,r⟩ := ship s sharp
    xtrop only [le,r,sharp.invoice f]
  · xtrop only [g,size,echo.gap]

end Tests

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
