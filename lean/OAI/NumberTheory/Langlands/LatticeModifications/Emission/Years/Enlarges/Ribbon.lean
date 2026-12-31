module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst

/-!
# Same reading through both layouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
variable {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {F : Face} {m : S.Records}

variable [Forge.DialLaw]

theorem Enlarges.ribbon (h : x.Enlarges U a b p s F m)
    {σ : Type} [Finite σ] {L : Daylot σ} (g : L.Ok F s) :
    ∃ z : Ruler (x.machine m) Idle (Probe.Line ℚ L.degree),
      z.Calibrated ((x.resize a).edict m U F) (L.stencil F) ∧
      z.Calibrated ((x.resize b).edict m U F) (L.stencil F) := by
  let : Encodable σ := Encodable.ofCountable _
  obtain ⟨_,i⟩ := h.src
  obtain ⟨_,j⟩ := h.tgt
  refine ⟨_,(i.drumAt g h.common (.of_forall fun _ => Set.inter_subset_left)).calibrated i,?_⟩
  exact (j.drumAt g h.common (.of_forall fun _ => Set.inter_subset_right)).calibrated j

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
