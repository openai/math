module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Whirl
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RoundLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Round trips are spins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open CategoryTheory.Langlands


open Supply PIT _root_.CategoryTheory DG

variable [SealLaw]

private theorem pairStatic
    {ι : Type} [Finite ι] {L : Lab ι} {A B : Scene L} {c : Seal.Mode}
    {f : A.seed.Map B.seed} {g : B.seed.Map A.seed} {u v i j}
    (a : A.Ready)
    (k : (A.sec c).P.Bench i) (l : (B.sec c).P.Bench j)
    (p : A.Points c (B.sec c) (.id _) ((B.gen c).pre f) 1 u)
    (q : B.Points c (A.sec c) (.id _) ((A.gen c).pre g) 1 v)
    (d : Nonempty (A.Drift c (f.comp g))) : StaticAll (DMap.h (u ≫ v)) := by
  have t := Lab.Route.enters_id L
  have x := (Scene.Points.iff_at k l t).mp p
  have y := (Scene.Points.iff_at l k t).mp q
  have z := (x.post y.shows).of_iso (Graph.Rep.isoPre y.gen.some f)
  rw [a.unique (fun _ h => a.complete c h) z d.some.drift]
  exact d.some.still

variable [CastLaw] [CanvasLaw] [DayLaw] [EnlargeLaw] [ShrinkLaw]

open Years

private theorem roundBoth [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {a b p s F m ν}
    (h : x.Shrinks U a b p s F m ν) (c : Seal.Mode) :
    StaticAll (DMap.h (x.enlarge U a b c F m ≫ x.shrink U a b c F m ν)) ∧
      StaticAll (DMap.h (x.shrink U a b c F m ν ≫ x.enlarge U a b c F m)) := by
  have i := h.small.choose_spec.lights c
  have j := h.large.choose_spec.lights c
  have k := h.enlarges.points c
  have l := (h.valid c).points
  refine ⟨pairStatic i.ready i.staffed.bench j.staffed.bench k l ?_,
    pairStatic j.ready j.staffed.bench i.staffed.bench l k ?_⟩
  · have w : (x.resize a).Spins U ν :=
      (h.region.and h.fits).mono fun t z => (((x t).bench.S.act_mono _) z.1).trans z.2
    unfold Hedge.Includes.seeds Hedge.Twirls.seeds
    erw [Graph.Map.box_comp,Hedge.Includes.graph_literal]
    exact h.small.hasDrift c ν w
  · erw [h.seeds_comp]
    exact h.large.hasDrift c ν h.spins

theorem realizeRound : RoundLaw :=
  ⟨fun h c => (roundBoth h c).1, fun h c => (roundBoth h c).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
