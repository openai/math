module

public import OAI.NumberTheory.Langlands.Low.Generic
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.Low.GAttainment
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.WireSys.PullStrict

/-! Attainment from windows along any precomposition. -/

public section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N M C : Ac.{0}} [Tensor N] [Tensor M]
    [GenericKit.{0}]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] [LengthComplete C]
    (F : TFun N (FB C))

theorem gen_attained
    (h : ∀ {d} (hd : 0 < d), (port F hd).sys.Attained) :
    (F.seq (genT C)).wireSys.Attained := by
  rw [TFun.wireSys, WireSys.pull_seq]
  have := genPort_attained F h
  let e : (((WireSys.ofCategory _).pull (genT C)).pull F).Emb (genPort F).sys :=
    ⟨.id _, fun _ _ _ => rfl, fun _ => div_one _⟩
  exact e.attained fun _ _ _ => ⟨_,rfl⟩

theorem gen_pre_attained
    (h : ∀ {d} (hd : 0 < d), (port F hd).sys.Attained)
    (G : TFun M N) :
    ((G.seq F).seq (genT C)).wireSys.Attained := by
  rw [TFun.wireSys, WireSys.pull_seq, WireSys.pull_seq, ← WireSys.pull_seq _ F]
  change ((F.seq (genT C)).wireSys.pull G).Attained
  have := gen_attained F h
  infer_instance

end OAI.NumberTheory.Langlands.Low
