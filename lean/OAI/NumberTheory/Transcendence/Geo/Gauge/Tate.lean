module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB

/-! # Character on H¹ of Gm

We call this character `BaseGauge.chi`. It corresponds to the **cohomological**
Tate line (i.e. ℚ(-1), of weight 2).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence
open Cell

variable {K : Type} [Field K] {s : K →+* ℂ}

namespace BaseGauge

variable (g h : BaseGauge s)

/-- Character on H¹ of Gm. -/
def chi : ℂ :=
  g.matrix _ _ (Gm.hbBasis (Sp.pt s) ℚ) () ()

@[simp] lemma one_chi : (1 : BaseGauge s).chi = 1 := by
  rw [chi, one_matrix, Matrix.one_apply_eq]

@[simp] lemma mul_chi : (g*h).chi = g.chi * h.chi := by
  rw [chi, mul_matrix, Matrix.mul_apply, Fintype.sum_unique]
  rfl

lemma act_Gm (x) :
    g.act (single (Gm K)) 1 x = g.chi • x := by
  apply ((Gm.hbBasis (Sp.pt s) ℚ).baseChange ℂ).equivFun.injective
  rw [← g.matrix_mulVec, map_smul]
  funext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]
  rfl

end BaseGauge

namespace Gauge
variable (g h : Gauge s)

lemma chi_ne_zero : g.chi ≠ 0 := by
  intro e
  have h := congrArg (fun x : Gauge s => x.chi) (mul_inv_cancel g)
  simp only [mul_toBaseGauge, one_toBaseGauge,
    BaseGauge.mul_chi, BaseGauge.one_chi, e, zero_mul, zero_ne_one] at h

end Gauge

/-- Invertibility after inverting Tate. -/
class GaugeRigidity : Prop where
  bijective {K : Type} [Field K] {s : K →+* ℂ} (g : BaseGauge s)
    (h : g.chi ≠ 0) (X : Cell (SchFT K)) (i : ℤ) :
    Function.Bijective (g.act X i)

def BaseGauge.toGauge [GaugeRigidity] (g : BaseGauge s) (h : g.chi ≠ 0) :
    Gauge s :=
  ⟨g, GaugeRigidity.bijective g h⟩

end OAI.NumberTheory.Transcendence
