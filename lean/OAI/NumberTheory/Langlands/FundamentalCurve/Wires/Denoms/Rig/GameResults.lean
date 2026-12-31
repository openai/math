module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Triangle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Horizon

/-!
# Game results from a rig with the wire laws

The horizon theorem is used only in the passage from wire horizon
criterion to game horizon criterion here. In particular we prove
regularity directly using residue compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

namespace Rig

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]

theorem graphRules [D.Workshop] [Pattern.CylRules G.K] [A.Rich] [W.Compactifies] :
    r.g.GraphRules where
  nontrivial _ := by
    have := r.s.nontrivial
    infer_instance
  empty := r.empty_chart (by simp)
  mem_iff := r.mem
  zero := r.zero
  add := r.add
  envelope := r.envelope
  smul := r.smul
  row := r.row
  keep := r.keep
  shift := r.shift
  flip := r.flip
  exists_gate p := r.exists_gate p
  exists_chain := r.chain
  regular := r.regular
  regular_map hd := r.regular_map hd
  dvd := r.dvd
  triangle h := r.triangle _ _ _ h
  regular_tube := r.regular_tube
  scalar := r.scalar

open Ground

variable [G.Places]

theorem horizon {γ} (h : D.Horizon γ) : r.g.Horizon γ where
  criterion {p} x {F} hf := by
    obtain ⟨w, _, f, a, e⟩ := r.lift_back (r.back_chart x) ∅
    change G.Tests r.s.nu _ _ ↔ ∀ _, _ ≤ farOrder γ r.s.nu _ _
    have eq : r.g.op₂ x = _ := funext (fun y => funext (fun z => (e y z).symm))
    have rat y z : W.score.rat (f y z) := a.rat ![y, z]
    have depth χ y z : r.s.nu χ (r.F.put w (f y z)) = W.score.nu χ (f y z) :=
      (r.good.pres w).depth _ (rat y z)
    rw [eq, (r.embed w).tests rat]
    simp_rw [farOrder, depth]
    exact (h.criterion a.selected hf).iff_tests

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
