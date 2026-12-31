module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Whistles.Whistle
public import OAI.NumberTheory.Langlands.BUPSlide
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Hears
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening.Rail
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square

/-!
# Widening commutes with riding actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m
variable {c : Seal.Mode}
local notation "N" => P.yr.plate U c F m
local notation "T" => P.wide.plate U c F m

lemma PairYears.Spans.dslide [SpanLaw] [DayLaw] [SealLaw]
    {A : Ac.{0}} [Tensor A] {w : A → ℝ} {k : (B).seeds.Carriage A}
    {e : Performance (N).C A} {f : Performance (T).C A}
    (a : P.Spans U r) (h : P.Both U bt n F m)
    (x : (N).Whistles w k e) (y : (T).Whistles w k f) :
    e.action.DSlide f.action (P.widen U c F m) := by
  have d := SpanLaw.widens a h c
  have b : (P.yr.scene U F m).Acoustic c := by
    refine ⟨(h.yr.choose_spec.lights c).ready, fun i j => ?_⟩
    obtain ⟨z,hz,p,u,v⟩ := d.source_narrow i j
    exact ⟨z,hz,p,u.1,v.2⟩
  exact b.dslide x ((h.wide.choose_spec.lights c).ready.clear c) y.factor
    (fun _ hz => d.shows hz) (d.rides x y)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
