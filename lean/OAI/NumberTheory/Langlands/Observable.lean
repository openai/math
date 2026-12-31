module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPre
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Panel preimage colength and specialization of a morphism image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

open scoped Ac

variable {R : Arith} [R.IsDense] {A B : R.Bundle}

theorem colen_pre (ha : A.Neutral) (hb : B.Neutral)
    {x : B.Panel} (hx : x.Bound) (f : Mor A.obj B.obj) :
    (x.pre f).colen = x.cost (A.map B f).range := by
  have k : B.IsSat (A.map B f).range f.range :=
    ⟨A.fiber_range B f,(ha.obj.coker hb.obj f).isBundle⟩
  obtain ⟨h₁,h₂⟩ := ha.obj.deg_ker_range hb.obj f
  rw [colen, cost, hx.widen_of_rat k.rational, k.sat_eq, rk_eq, rk_eq, rk_eq,
    sb_pre, sb_adjoin, R.deg_pull, show A.deg = 0 from ha.obj.deg, h₁]
  have h := R.deg_sup_add_deg_inf x.sb f.range
  rw [h₂] at h
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open scoped Ac
open ArithmeticIntersections.Arith.Bundle.Panel

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  (M : S.ArithModel) [M.R.IsDense] {X Y : C}

theorem colen_prePan (hx : (M.bundle X).Neutral) (hy : (M.bundle Y).Neutral)
    (f : Mor X Y) {x : M.Pan Y} (h : x.Bound) :
    (M.prePan f x).colen = x.cost (M.cut (S.map f ⊤)) := by
  rw [M.cut_map, show M.cut (⊤ : S.pred X) = ⊤ from M.emb.app_top, Mor.push_top]
  exact colen_pre hx hy h _

end OAI.NumberTheory.Langlands.WireSys.ArithModel
