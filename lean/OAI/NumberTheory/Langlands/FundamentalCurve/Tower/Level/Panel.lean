module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Day
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic

/-!
Generic wire graphs.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Panel

variable (L : T.Level) {X Y Z : B.R.NG}

theorem house (X) : L.unary.mass (L.house X) = L.wires.size X := by
  change (len _).sb (⊤ : Sb (B.R.ng X)) = (len _).rk (aid (B.R.ng X))
  simp

omit [SecondCountableTopology T.K] in
private noncomputable abbrev M : L.unary.Model :=
  L.D.sub.toClosed.model (B.R.nWeak.seq B.R.ng).ppModel

variable [ResolutionAPI false]

theorem incl {f : Mor X Y} (hf : L.wires.rat f) :
    L.D.sub.incl (L.panel f) = (B.R.ng.map f).graph :=
  L.incl_takeCut ((L.wireRat_iff f).mp hf).2

set_option backward.isDefEq.respectTransparency.types false in
private theorem mem {f : Mor X Y} (hf : L.wires.rat f) (x y) :
    (M L).mem (L.panel f) ((M L).pair x y) ↔ B.R.ng.map f x = y := by
  change (fun (p : Sb _) => _ ∈ p) (L.D.sub.incl (L.panel f)) ↔ _
  erw [incl L hf]
  refine (Mor.mem_graph).trans ?_
  erw [← Bundle.map_fst (B.R.ofNG X) (B.R.ofNG Y), ← Bundle.map_snd (B.R.ofNG X) (B.R.ofNG Y)]
  change B.R.ng.map f ((M L).act bip.fst ((M L).pair x y)) = (M L).act bip.snd ((M L).pair x y) ↔ _
  simp

theorem fn {f : Mor X Y} (hf : L.wires.rat f) :
    L.unary.IsFn (L.panel f) :=
  (M L).isFn_of_mem _ _ (mem L hf)

theorem ker {f : Mor X Y} (hf : L.wires.rat f) :
    L.D.sub.incl (L.unary.ker (L.panel f)) = (B.R.ng.map f).ker := by
  refine Sb.ext fun x => ?_
  rw [Mor.mem_ker]
  exact ((M L).mem_ker ..).trans (mem L hf ..)

theorem ran {f : Mor X Y} (hf : L.wires.rat f) :
    L.D.sub.incl (L.unary.ran (L.panel f)) = (B.R.ng.map f).range := by
  refine Sb.ext fun x => ?_
  rw [Mor.mem_range]
  exact ((M L).mem_ran ..).trans (exists_congr fun _ => mem L hf ..)

variable [L.CoreScores]

set_option backward.isDefEq.respectTransparency.types false in
theorem idn (X) : L.panel (aid X) = L.unary.graph (aid _) := by
  refine ((M L).eq_iff ..).mpr fun x => ?_
  erw [← (M L).pair_eta x, (M L).pair_mem_graph, mem L (L.wires.clear_aid X).rat]
  simp
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem seq {f : Mor X Y} {g : Mor Y Z} (hf : L.wires.rat f) (hg : L.wires.rat g) :
    L.panel (f ≫ₐ g) = L.unary.seq (L.panel f) (L.panel g) := by
  refine ((M L).eq_iff ..).mpr fun x => ?_
  rw [← (M L).pair_eta x, (M L).pair_mem_seq, mem L (L.wires.seq.rat hf hg)]
  simp [mem L hf, mem L hg]

set_option backward.isDefEq.respectTransparency.types false in
theorem plus {f g : Mor X Y} (hf : L.wires.rat f) (hg : L.wires.rat g) :
    L.panel (f + g) = L.unary.plus (L.panel f) (L.panel g) := by
  refine ((M L).eq_iff ..).mpr fun x => ?_
  rw [← (M L).pair_eta x, (M L).pair_mem_plus, mem L (L.wires.score.rat_add hf hg)]
  simp [mem L hf, mem L hg]
  rfl

theorem tr [T.WireTransition] {f : Mor X Y} (hf : L.wires.rat f) (z : L.Z) :
    L.panel (L.wires.score.tr z f) = L.D.action.act z (L.panel f) := by
  apply L.D.sub.incl.injective
  erw [incl L (L.wires.score.rat_tr z hf), ← L.D.eval_incl, incl L hf]
  exact L.arrowTr_graph hf z

end Panel

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
