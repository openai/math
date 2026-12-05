module
public import OAI.Yamabe.Sobolev.HilbertSections

namespace OAI

/-! Totalization trick: the fallback predicate agrees with a given one if the latter
defines a Hilbert space, and is the zero space otherwise. -/

public noncomputable section
namespace Yamabe.Sobolev

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
def fallbackRK (p : (X → E) → Prop) : (X → E) → Prop :=
  if HasHilbertTopology p then p else (· = 0)

lemma fallbackRK_iff {p : (X → E) → Prop} (h : HasHilbertTopology p) {f : X → E} :
    fallbackRK p f ↔ p f := by
  unfold fallbackRK
  rw [ite_eq_left h]

instance (p : (X → E) → Prop) : HasHilbertTopology (fallbackRK p) := by
  unfold fallbackRK
  split
  · assumption
  · refine .of_range ℝ (fun _ => 0) ?_
    exact fun f => ⟨by rintro rfl; exact ⟨0, fun _ => rfl⟩, fun ⟨_, h⟩ => funext fun x => (h x).symm⟩

end Yamabe.Sobolev

end

end OAI
