module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.LiftsCoherence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb

/-!
# Restrict the wires in lift statements
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

public noncomputable section

open ArithmeticIntersections Arith

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {S T : WireSys D}

/-- Change starting wires. -/
@[expose] def onWires (M : S.ArithModel) (i : TFun C D) :
    (S.pull i).ArithModel :=
  ⟨M.R, i.seq M.F,
    (castEmb (M.R.wireOver_seq i M.F).symm).comp (M.emb.pull i)⟩

theorem onWires_cut (M : S.ArithModel) (i : TFun C D) {X} (p : (S.pull i).pred X) :
    (M.onWires i).cut p = M.cut p := rfl

variable {M : S.ArithModel} {N : T.ArithModel} {f : S.Emb T} {m : BasedTMap M.F N.F}

theorem ScaledLift.onWires (h : M.ScaledLift N f m) (i : TFun C D) :
    (M.onWires i).ScaledLift (N.onWires i) (f.pull i) (m.restrict i) :=
  ⟨fun _ p => h.1 p, h.2⟩

theorem ScaledLift.onWires_id {N : S.ArithModel} {m : BasedTMap M.F N.F}
    (h : M.ScaledLift N (.id _) m) (i : TFun C D) :
    (M.onWires i).ScaledLift (N.onWires i) (.id _) (m.restrict i) := by
  rw [← Emb.pull_id]
  exact h.onWires i

end
end OAI.NumberTheory.Langlands.WireSys.ArithModel

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

variable {C D : Ac} [Tensor C] [Tensor D] {R S T : Arith}
  {F : TFun C R.B} {G : TFun C S.B} {H : TFun C T.B}

theorem seq_restrict (m : BasedTMap F G) (n : BasedTMap G H) (i : TFun D C) :
    (m.seq n).restrict i = (m.restrict i).seq (n.restrict i) := rfl

theorem id_restrict (F : TFun C R.B) (i : TFun D C) :
    (BasedTMap.id F).restrict i = BasedTMap.id (i.seq F) := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap
