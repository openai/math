module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular.Couple

/-!
# Roll stroke cuff pair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply _root_.CategoryTheory DG Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

lemma PairYears.Regular.roll_pair (h : P.Regular U r s) (c : P.Both U bt n F m)
    {x : (W).seeds.Obj} {p d : (W).seeds.edge x x}
    (v : P.WireFits U F m s p d) (t : (W).edict.Packet) :
    Ac.CuffPair ((W).roll.stroke p t) (h.raw (m := m) ((W).plate x t.val))
      ((W).roll.stroke d t) := by
  let a : Abacus (P.yr.machine m) Idle (W).edict.Packet :=
    ⟨(W).stamp, ⟨⟨fun _ => t.val.box, fun _ => 0⟩, fun _ => t.val.tag⟩⟩
  exact h.stroke a c v t

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
