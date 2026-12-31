module

public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.AcOp
public import OAI.CategoryTheory.Langlands.AbelContra
import OAI.CategoryTheory.Langlands.ContraOp
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.SeparationOp

/-!
# Transfer of separation by anti-equivalence

Caller may import `OAI.NumberTheory.Langlands.AbelOp` to get `Abel C.op`.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    [Abel C.op]
    {D : Ac} [Abel D] [Measured D] [LengthComplete D] [QLinear D]

theorem SepAt.reflect {n : ℕ} {ε : ℝ} (h : SepAt C n ε)
    (e : AntiEquivA C D) (he : ∀ X, len D (e.f X) = len C X) :
    SepAt D n ε := by
  refine h.op.map (AF.scales_one_iff.mpr ⟨e.fromOp.exact, ?_⟩)
  intro X
  exact he X.unop

theorem Separating.reflect (h : Separating C)
    (e : AntiEquivA C D) (he : ∀ X, len D (e.f X) = len C X) :
    Separating D := fun ε hε => (h ε hε).mono (fun _ hn => hn.reflect e he)

end OAI.NumberTheory.Langlands
