module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.ObsChart
public import OAI.NumberTheory.Langlands.TFun

/-!
# Reading charts at ports and full wire systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Tensor C] [Tensor D]
  {F : TFun K C} {G : TFun K D} {X Y Z : K}

variable {E : Ac.{0}} [Abel E] [Measured E]
  {V : AF K E} (v : Porthole V)

theorem portChart (p : Sb (V X)) (f : Mor X Y)
    (h : v.sys.map f (v.tag p) = ⊤ ∧ v.sys.mass Y = rk (v.tag p)) :
    p.Chart (V.map f) := by
  obtain ⟨i,j⟩ := h
  change (V.map f).push p = ⊤ at i
  rw [v.mass_eq, v.rk_tag, Porthole.rank] at j
  rw [Sb.chart_iff, i, Length.sb_top]
  exact ⟨(div_left_inj' v.pos.ne').mp j.symm, rfl⟩

theorem portCochart (p : Sb (V X)) (f : Mor Y X)
    (h : v.sys.pre f (v.tag p) = ⊥ ∧ v.sys.mass Y = v.sys.mass X - rk (v.tag p)) :
    p.Cochart (V.map f) := by
  obtain ⟨i,j⟩ := h
  change (V.map f).pull p = ⊥ at i
  rw [v.mass_eq, v.mass_eq, v.rk_tag, Porthole.rank, Porthole.rank,
    ← sub_div, div_left_inj' v.pos.ne'] at j
  rw [Sb.cochart_iff, i, Length.sb_bot, j, add_sub_cancel]
  exact ⟨rfl, rfl⟩

variable (F) [Abel C] [Measured C] [TensorMeasured C]

theorem wireChart (p : F.wireSys.pred X) (f : Mor X Y)
    (h : F.wireSys.map f p = ⊤ ∧ F.wireSys.mass Y = rk p) :
    Sb.Chart p (F.map f) := by
  obtain ⟨i,j⟩ := h
  change (F.map f).push p = ⊤ at i
  rw [Sb.chart_iff, i, Length.sb_top]
  exact ⟨j.symm.trans (WireSys.mass_ofCategory C (F Y)), rfl⟩

theorem wireCochart (p : F.wireSys.pred X) (f : Mor Y X)
    (h : F.wireSys.pre f p = ⊥ ∧ F.wireSys.mass Y = F.wireSys.mass X - rk p) :
    Sb.Cochart p (F.map f) := by
  obtain ⟨i,j⟩ := h
  change (F.map f).pull p = ⊥ at i
  rw [Sb.cochart_iff, i, Length.sb_bot, ← WireSys.mass_ofCategory, ← WireSys.mass_ofCategory]
  change rk p + F.wireSys.mass Y = F.wireSys.mass X ∧ _
  rw [j, add_sub_cancel]
  exact ⟨rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
