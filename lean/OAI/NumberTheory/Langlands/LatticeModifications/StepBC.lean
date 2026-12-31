module

public import OAI.NumberTheory.Langlands.LatticeModifications.Down
public import OAI.NumberTheory.Langlands.ChangeMap
public import OAI.NumberTheory.Langlands.SpanMap

import OAI.Algebra.Langlands.SpanSquare

/-!
# Base change of a step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Algebra.Langlands

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}
variable {R' B' : Type} [CommRing R'] [CommRing B']
variable {V' : Type} [AddCommGroup V'] [Module R' V']
variable {z' : R'} {π' : R' →+* B'} {L' M' : Submodule R' V'}
variable {σ : R →+* R'} {τ : B →+* B'} {f : V →ₛₗ[σ] V'}

open scoped Pointwise

section Quot

variable (e : τ.comp π = π'.comp σ)
    (hl : ∀ x ∈ L, f x ∈ L') (hm : ∀ x ∈ M, f x ∈ M')

include hm in
lemma stepKernel_le_comap :
    stepKernel π L M ≤ (stepKernel π' L' M').comap (Change.map e (f.restrict hl)) := by
  rw [stepKernel, spanMap_le]
  intro x hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Change.map_toChange]
  exact change_mem_stepKernel (hm _ hx)

/-- Functoriality on step quotients. -/
def stepQuotMap (e : τ.comp π = π'.comp σ)
    (hl : ∀ x ∈ L, f x ∈ L') (hm : ∀ x ∈ M, f x ∈ M') :
    StepQuot π L M →ₛₗ[τ] StepQuot π' L' M' :=
  Submodule.mapQ _ _ _ (stepKernel_le_comap e hl hm)

@[simp]
lemma stepQuotMap_apply (x : L) :
    stepQuotMap e hl hm (stepQuot π L M x) =
      stepQuot π' L' M' ⟨f x, hl _ x.2⟩ :=
  congrArg (stepKernel π' L' M').mkQ (Change.map_toChange e (f.restrict hl) x)

lemma spanMap_stepKernel (h : M ≤ L) :
    spanMap (Change.map e (f.restrict hl)) (stepKernel π L M) =
      stepKernel π' L' (spanMap f M) := by
  rw [stepKernel, spanMap_square (Change.map_toChange e (f.restrict hl)),
    spanMap_restrict_comap hl h]
  rfl

private lemma isBC_mapQ_of_eq {p : Submodule R V} {p' : Submodule R' V'}
    (hf : IsBC f) (hp : p ≤ p'.comap f) (he : spanMap f p = p') :
    IsBC (p.mapQ _ f hp) := by
  subst p'
  exact hf.mapQ _

lemma isBC_stepQuotMap (h : M ≤ L) (hf : IsBC (f.restrict hl)) (he : spanMap f M = M') :
    IsBC (stepQuotMap e hl hm) := by
  apply isBC_mapQ_of_eq (hf.change e)
  rw [spanMap_stepKernel e hl h, he]

end Quot

section

variable (e : τ.comp π = π'.comp σ) (ez : σ z = z')
    (hl : ∀ x ∈ L, f x ∈ L') (hf : IsBC (f.restrict hl))

include e ez hf in
lemma IsModification.baseChange (h : IsModification z π r L M) :
    IsModification z' π' r L' (spanMap f M) where
  le := (spanMap_mono h.le).trans_eq (hf.spanMap_eq hl)
  smul_mem := by
    have hs : z • L ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      exact h.smul_mem hx
    have hs' : z' • L' ≤ spanMap f M := by
      rw [← hf.spanMap_eq hl, ← ez, ← spanMap_smul]
      exact spanMap_mono hs
    exact fun x hx ↦ hs' ⟨x, hx, rfl⟩
  hasRank := h.hasRank.baseChange
    (isBC_stepQuotMap e hl (fun _ hx ↦ mem_spanMap hx) h.le hf rfl)

lemma IsModification.point_baseChange (h : IsModification z π r L M) :
    (h.baseChange e ez hl hf).point = h.point.map (hf.change e) :=
  QuotientPoint.ext (spanMap_stepKernel e hl h.le).symm

include ez in
lemma modify_map (H : Leg z π) (H' : Leg z' π')
    (x : QuotientPoint B (Change π L) r) :
    modify (x.map (hf.change e)) = spanMap f (modify x) := by
  have h := ((isModification_modify x H).baseChange e ez hl hf).modify_point H'
  rwa [IsModification.point_baseChange e ez hl hf (isModification_modify x H), point_modify x H] at h

end
end OAI.NumberTheory.Langlands.LatticeModifications
