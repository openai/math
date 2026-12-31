module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WireLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Fin
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RollPair
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.FinRaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.WireSupply
import OAI.NumberTheory.Langlands.Ac.CuffPair.Fins

/-!
# Suspending a seed at smaller width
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

local notation "T" => P.wide.plate U c F m
local notation "N" => P.yr.plate U c F m
local notation "θ" => P.widen U c F m

lemma PairYears.Fin.suspend [WireLaw] [SpanLaw] {a : Endo (P.array U).cat}
    (f : P.Fin U s a) (h : P.Regular U r s) (u : P.Both U bt n F m)
    (x : (W).seeds.Obj) :
    ∃ (p : (W).seeds.edge x x)
      (q : (T).gen.obj x ⟶ (θ).obj ((N).gen.obj x)),
      TriCat.Cuff (C := (T).C.triCat) ((T).gen.map p) q ∧
      ∀ t, ExactA (a.app _) ((W).roll.stroke p t) := by
  obtain ⟨p, d, e⟩ := h.wires u x
  have w := SpanLaw.widens ⟨_, h⟩ u c
  obtain ⟨q, k⟩ := w.pinned
  refine ⟨p, q.app x, ⟨_, WireLaw.certifies h u e c w k⟩, fun t => ?_⟩
  exact ((h.roll_pair u e t).fin a (f.raw_ker h u _)).dp

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
