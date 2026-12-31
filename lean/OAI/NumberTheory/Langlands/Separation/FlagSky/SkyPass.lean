module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyObj
public import OAI.NumberTheory.Langlands.ScoreRep
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.RankLimit.ScorePassTensor
import OAI.NumberTheory.Langlands.RankLimit.ScorePassLift
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Passing scores through normalized rank limits
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

variable {I : Type} [Weather I]

variable {A : I → Stage} {X Y : Obj A}

abbrev SeqScore (X : Obj A) := ∀ i, Score (X.sb i)

structure Pass (f : SeqScore X) (F : Score X.Lat) : Prop where
  src : ∀ i, (f i).L2
  tgt : F.L2
  has : X.lim.HasScore f F

structure Strong (f : SeqScore X) (F : Score X.Lat) : Prop where
  src : ∀ i, (f i).L2
  tgt : F.L2
  rep : X.lim.Rep (fun i => ⟨f i, src i⟩) ⟨F,tgt⟩

theorem strong {f : ∀ i, Score2 (X.sb i)} {F : Score2 X.Lat}
    (h : X.lim.Rep f F) : Strong (X:=X) (fun i => f i) F :=
  ⟨fun i => (f i).l2, F.l2, h⟩

variable {f g : SeqScore X} {F G : Score X.Lat}

theorem Strong.pass (h : Strong f F) : Pass f F :=
  ⟨h.src,h.tgt,h.rep.hasScore⟩

theorem strong_zero (X : Obj A) : Strong (fun _ => 0) (0 : Score X.Lat) :=
  strong X.lim.rep_zero

theorem Pass.add (hf : Pass f F) (hg : Pass g G) :
    Pass (fun i => f i + g i) (F+G) :=
  ⟨fun i => (hf.src i).add (hg.src i), hf.tgt.add hg.tgt, hf.has.add hg.has⟩

theorem Strong.add (hf : Strong f F) (hg : Strong g G) :
    Strong (fun i => f i + g i) (F+G) :=
  strong (hf.rep.add hg.rep)

theorem Pass.arrow (hf : Pass f F) (p : Arrow X Y) :
    Pass (fun i => (p.hom i).mapScore (f i)) (p.lift.mapScore F) :=
  ⟨fun i => (hf.src i).mapScore _, hf.tgt.mapScore _,
    hf.has.via_hom _ _ _ fun _ => (p.lift_lim _).symm⟩

theorem Strong.arrow (hf : Strong f F) (p : Arrow X Y) :
    Strong (fun i => (p.hom i).mapScore (f i)) (p.lift.mapScore F) :=
  strong (hf.rep.via_hom Y.lim p.hom p.lift (fun _ => (p.lift_lim _).symm)
    tendsto_const_nhds (by simpa using p.coef))

theorem Pass.lower_d2 (hf : Pass f F) (hg : Pass g G)
    {r : ℝ} (hr : r < F.d2 G) :
    ∀ᶠ i in (skyU I).f, r < (f i).nd2 (g i) := by
  have h := RankLimit.HasScore.lower_d2 (f:=fun i => ⟨_,hf.src i⟩) (g:=fun i => ⟨_,hg.src i⟩)
    hf.has hg.has hr
  simpa [Obj.mult, Score.nd2, div_eq_inv_mul] using h

theorem Strong.d2 (hf : Strong f F) (hg : Strong g G) :
    Tendsto (fun i => (f i).nd2 (g i)) (skyU I).f (𝓝 (F.d2 G)) := by
  simpa [Obj.mult, Score.nd2, div_eq_inv_mul] using hf.rep.tendsto_d2 hg.rep

theorem Strong.d1 (hf : Strong f F) (hg : Strong g G) :
    Tendsto (fun i => (f i).nd1 (g i)) (skyU I).f (𝓝 (F.d1 G)) := by
  simpa [Obj.mult, Score.nd1, div_eq_inv_mul] using hf.rep.weak.tendsto_d1 hg.rep.weak


theorem Pass.eq (hf : Pass f F) (hg : Pass g G)
    (h : ∀ ε > 0, ∀ᶠ i in (skyU I).f, (f i).nd2 (g i) ≤ ε) :
    F = G := by
  apply Score.eq_of_d2_eq_zero hf.tgt hg.tgt
  refine le_antisymm ?_ (Score.d2_nonneg ..)
  by_contra! hh
  obtain ⟨ε,hε,hε'⟩ := exists_between hh
  obtain ⟨_,lt,le⟩ := ((hf.lower_d2 hg hε').and (h _ hε)).exists
  exact lt.not_ge le

theorem pass_some (lf : ∀ i, (f i).L2) (B : ℝ)
    (b : ∀ᶠ i in (skyU I).f, (f i).nd2 0 ^ 2 ≤ B) :
    ∃ F, Pass f F ∧ Tendsto (fun i => (f i).nd1 0) (skyU I).f (𝓝 (F.d1 0)) := by
  obtain ⟨F,h⟩ := X.lim.exists_weakRep (f:=fun i => ⟨_, lf i⟩) ⟨B, by
    simpa [Score.nd2_zero_sq, Score.npair, Obj.mult, div_eq_inv_mul] using b⟩
  refine ⟨F, ⟨lf,F.l2,h.hasScore⟩, ?_⟩
  simpa [Obj.mult, Score.nd1, div_eq_inv_mul] using h.tendsto_d1 X.lim.rep_zero.weak

theorem strong_some (h : F.L2) :
    ∃ f, Strong f F ∧ ∀ i, (f i).Bounded := by
  obtain ⟨g,hg⟩ := X.lim.lift_rep X.surj ⟨_,h⟩
  obtain ⟨s,-,hs,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨j,hj⟩ := UFrame.CI.exists_tendsto (skyU I)
  have near (i : I) : ∃ p : Score2 (X.sb i), p.Bounded ∧
      √(X.mult i) * dist (g i) p ≤ s (j i) := by
    have ht : Tendsto (fun t => √(X.mult i) * dist (g i) ((g i).clip (-t) t))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=g i)).dist (g i).tendsto_clip_symm |>.const_mul (√(X.mult i))
    obtain ⟨t,b⟩ := (ht.eventually (ge_mem_nhds (hs (j i)))).exists
    exact ⟨(g i).clip (-t) t, Score.bounded_clip .., b⟩
  choose f b d using near
  refine ⟨_, strong (hg.stable (g:=f) ?_), b⟩
  exact squeeze_zero (fun i => by positivity) d (lim.comp hj)

end OAI.NumberTheory.Langlands.Separation.FlagSky
