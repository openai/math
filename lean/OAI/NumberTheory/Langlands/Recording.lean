module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.EP
public import OAI.NumberTheory.Langlands.Cloud.Record

/-! Invoice as a Test through the Scene. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] {ι : Type*}

namespace Low.Door

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {A : Cloud} [A.Central] {F : TFun A.N (FB C)} {L : Door A F}
  {X : A.N} {d : ℝ} {hd : 0 < d}

lemma pair_finSup {p : ι → Sb (win d (F X))} {q} (s : Finset ι)
    (h : ∀ i, L.Pair hd (p i) (q i)) :
    L.Pair hd (s.sup p) (s.sup q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty]
    exact L.bot _ _
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact L.sup (h _) ih

end Low.Door

namespace ArithmeticShtukas.Showroom.Scene

open Display
variable [Serre.Available.{0}] [Brew] [Blend] {I M : Type} {B : Cloud} [B.Central]
  {D : DiskChart} {V : UFrame M} {S : Slots B D V} {a : Band D} {U : UFrame I}
  {P : Pod B D} {r : Rig S a U} {R : Stage B} (T : Scene r R) (h : r.Holds P)
lemma test_finSup {X} {d} {hd : 0 < d} (s : Finset ι) {p : ι → T.act.Cut d X}
    (hp : ∀ i, T.act.door.On hd (p i)) :
    ∃ t : r.actor.Test, t.gap = rk (s.sup p) ∧
    ∀ z, (t.sp (r.ep z)).gap = rk (s.sup fun i => (T.ep h z).wash hd (p i)) := by
  obtain ⟨t, ht, ht'⟩ := Cloud.test_sup s (fun i => T.act.door.cut hd (p i))
  refine ⟨t, ht.trans ?_, fun z => (ht' (r.ep z)).trans ?_⟩
  · exact T.act.door.size (Low.Door.pair_finSup _ fun i => (hp i).pair)
  · exact T.ends.door.size (Low.Door.pair_finSup _ fun i => (T.ep h z).pair (hp i).pair)

end ArithmeticShtukas.Showroom.Scene
end OAI.NumberTheory.Langlands
