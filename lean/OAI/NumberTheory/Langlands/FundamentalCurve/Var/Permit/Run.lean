module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Permit.Photo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Permit.Equip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Racing

/-!
# Road complete
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {n : ℕ} {F : Table T n} {G : FlagChain L n}
variable {y : Fin (n+1) → ℝ} {η δ : ℝ}

namespace Permit
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable (a : Permit P b K A Y B T income)
include a

lemma road [Nonempty ι] (pn : 0 < n) (hg : K.regular G)
    {C : ∀ i, G.Cell i} (hc : ∀ i, K.reg (C i).val) :
    K.Road G C Y A := by
  intro R PR δ pδ
  have pR : 0 ≤ R := by linarith
  let η := δ / (1+5*R)
  have pos : 0 < η := by unfold η; positivity
  have sm : (1+5*R)*η ≤ δ := (mul_div_cancel₀ _ (by positivity)).le
  have small : η ≤ δ := (le_mul_of_one_le_left pos.le (by linarith)).trans sm
  obtain ⟨_,B',_,a',F,c,G',sh,w,t⟩ := a.equip pn hg hc pos
  obtain ⟨k,bo⟩ := a'.accord R
  refine ⟨G',fun i => sh.cell (c i),F.path V B' Y k R,
    ⟨fun i => (t.cut i).trans small, fun i => (t.mark i).trans small⟩,
    a'.lip bo pR F,a'.steady bo sh pR pδ,
    a'.high bo pR,a'.low bo sh pR pos sm (by rw [Kite.rate,G.cut_zero,a.bot])
      (by rw [Kite.rate,G.cut_last]) w,?_⟩
  intro x p q i l hx ck v
  exact a'.capture bo sh pR ck hx w pos sm v (c i)

lemma drive (s : K.Laws) (pn : 0 < n) (hg : K.regular G)
    {C : ∀ i, G.Cell i} (hc : ∀ i, K.reg (C i).val) :
    K.SessionOK G C Y A := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Kite.idle s hg a.pd hc
  | inr _ => exact (a.road pn hg hc).success s hg a.pd

end Permit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
