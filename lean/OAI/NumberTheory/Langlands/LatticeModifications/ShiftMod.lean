module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepBC
public import OAI.NumberTheory.Langlands.LatticeModifications.Inverts.Shift

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # Central translation of modifications -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {B : Type} [CommRing B] {z : R} {π : R →+* B}
variable (h : Inverts z V) (i : ℤ) {L M : Submodule R V} {r : ℕ}

namespace Inverts

lemma shift_span (L : Submodule R V) :
    h.shift i L = spanMap (h.vec i).toLinearMap L :=
  spanMap_eq_map.symm

lemma rank_shift (hr : HasRank R L r) : HasRank R (h.shift i L) r :=
  hr.equiv (h.shiftEquiv i L)

lemma span_shift {R' V' : Type} [CommRing R'] [AddCommGroup V'] [Module R' V']
    {z' : R'} (h' : Inverts z' V') {σ : R →+* R'}
    (f : V →ₛₗ[σ] V') (e : σ z = z') (L : Submodule R V) :
    spanMap f (h.shift i L) = h'.shift i (spanMap f L) := by
  have hf : f.comp (h.vec i).toLinearMap =
      (h'.vec i).toLinearMap.comp f :=
    LinearMap.ext (h.map_vec h' f e i)
  rw [shift_span, shift_span, ← spanMap_comp, ← spanMap_comp, hf]

end Inverts

lemma IsModification.shift (hm : IsModification z π r L M) :
    IsModification z π r (h.shift i L) (h.shift i M) := by
  rw [h.shift_span i M]
  refine hm.baseChange (τ := RingHom.id B) rfl rfl (fun x hx => ⟨x, hx, rfl⟩) ?_
  exact .equiv (h.shiftEquiv i L)

lemma Inverts.mod_shift :
    IsModification z π r (h.shift i L) (h.shift i M) ↔ IsModification z π r L M :=
  ⟨fun hm => by simpa using hm.shift h (-i), IsModification.shift h i⟩

end OAI.NumberTheory.Langlands.LatticeModifications
