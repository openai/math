module

public import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
public import OAI.NumberTheory.Langlands.LocalChar.Finite
public import OAI.NumberTheory.Langlands.PNT.IdealTheorem

/-! Hecke PNT interface (Paper 1, `uni:prime`). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {F : Type} [Field F] [NumberField F]

/-- Value at a uniformizer (or zero for ramified component). -/
def HeckeChar.atPrime (χ : HeckeChar F) (v : FinPlace F) : ℂ :=
  (χ.localComponent v.toPlace).roots.sum

lemma HeckeChar.atPrime_norm_le {χ : HeckeChar F} (hu : χ.IsUnitary)
    (v : FinPlace F) : ‖χ.atPrime v‖ ≤ 1 := by
  unfold atPrime LocalChar.roots
  split
  · rw [Multiset.sum_singleton]
    exact (hu _).le
  · simp

namespace PNT

open Classical in
class HeckePNT : Prop extends IdealTheorem where
  character {F : Type} [Field F] [NumberField F] (χ : HeckeChar F)
    (hu : χ.IsUnitary) (ht : χ.IsNormPow → χ = 1) :
    HasPNT (ideals F) χ.atPrime (if χ = 1 then 1 else 0)

end OAI.NumberTheory.Langlands.PNT
