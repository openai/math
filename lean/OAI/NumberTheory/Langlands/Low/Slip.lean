module

public import OAI.NumberTheory.Langlands.Low.Generic
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.GenRedGap

/-! # A width specialization and its asymptotic metric -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands
open Filter Topology WireSys

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {N : Ac.{0}} [Tensor N] (F : TFun N (FB C))

def slip' : (F.seq (genT C)).wireSys.Spec (genPort F).sys where
  sp p := p
  sp_top := rfl
  sp_bot := rfl
  inc _ _ _ h := h
  rk_sp _ := div_one _
  sp_cyl Y {X} p := by
    change _ = (genPort F).cyl Y p
    rw [genPort_cyl]
    have he : ((F.seq (genT C)).mul X Y).hom = (gen C).map (F.mul X Y).hom :=
      Mor.aid_seq ((gen C).map (F.mul X Y).hom)
    erw [Sb.tensor_top, ← he]
    rfl

def slip {d} (hd : 0 < d) : (F.seq (genT C)).wireSys.Spec (port F hd).sys :=
  (genSpec F hd).comp (slip' F)

theorem slip_limit {X} (p q : (F.seq (genT C)).wireSys.pred X) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, ∀ hd : 0 < d,
      |dist ((slip F hd).sp p) ((slip F hd).sp q) - dist p q| < ε := by
  filter_upwards [(Metric.tendsto_nhds.mp
    (tendsto_rdist_genRed (A := F X) p q)) ε pos] with d h hd
  rw [Real.dist_eq] at h
  have eq : dist ((slip F hd).sp p) ((slip F hd).sp q) =
      rdist (genRed d (B := F X) p) (genRed d q) / d := by
    change rdist _ _ = _
    rw [rdist_eq, rdist_eq, sub_div]
    rfl
  rw [eq]
  exact h

end OAI.NumberTheory.Langlands.Low
