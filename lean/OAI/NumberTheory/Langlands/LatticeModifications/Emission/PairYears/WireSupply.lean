module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.WireFits.Wire
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Flat
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inlet

/-!
# Existence of period pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "M" => P.yr.machine m
local notation "B" => Theme.Show.bill (P.yr.stage U) F m

lemma legal (a : Grain (M).N) (f : ∀ i, (P.yr i).bench.Arr (a.aux i) (a.aux i))
    (h : ∀ᶠ i in U.f, (P.yr i).bench.s.Supports (P.yr i).regionSeed (f i)) :
    (B).grove.hedge.Legal (Shoot.fromWire _ a a rfl f) where
  width := .of_forall fun _ => le_rfl
  supports := h.mono fun i c =>
    Shuttle.supports_ofEq (x := a.atom i) (y := a.atom i) (P.yr i).bench.s ((M).R i) rfl
      (f := f i) c
  accepts := .of_forall fun _ => trivial

lemma Regular.wires (h : P.Regular U r s) (c : P.Both U bt n F m) (x : (B).seeds.Obj) :
    ∃ p d : (B).seeds.edge x x, P.WireFits U F m s p d := by
  classical
  obtain ⟨z, t⟩ := x
  let a := (B).grove.grain z
  let T i (fg : (P.yr i).bench.Arr (a.aux i) (a.aux i) ×
      (P.yr i).bench.Arr (a.aux i) (a.aux i)) :=
    (P.yr i).bench.s.Supports (P.yr i).regionSeed fg.1 ∧
    (P.yr i).bench.s.Supports (P.yr i).regionSeed fg.2 ∧
    (s i).Fits fg.1 fg.2
  have ex : ∀ᶠ i in U.f, ∃ fg, T i fg := by
    filter_upwards [h.usable, c.yr.choose_spec.scenery.regionSeed] with i v b
    obtain ⟨f,g,z⟩ := v.choose_spec.supply (a.aux i) _ b
    exact ⟨(f,g),z⟩
  let fg i := if e : ∃ fg, T i fg then e.choose else (0, 0)
  have p : ∀ᶠ i in U.f, T i (fg i) :=
    ex.mono fun i e => by simpa only [fg, dite_eq_left e] using e.choose_spec
  let l : (B).grove.edge z z :=
    ⟨_, legal (P := P) (F := F) (U := U) a (fun i => (fg i).1) (p.mono fun i e => e.1)⟩
  let r : (B).grove.edge z z :=
    ⟨_, legal (P := P) (F := F) (U := U) a (fun i => (fg i).2) (p.mono fun i e => e.2.1)⟩
  let edge (k : (B).grove.edge z z) : (B).seeds.edge (z,t) (z,t) :=
    .horizontal (G := (B).grove.graph) (x := z) (y := z) k t
  refine ⟨edge l, edge r, ?_⟩
  exact p.mono fun i e => ⟨_, _, rfl, rfl, e.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
