module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations

/-!
# A criterion by compatibility on conjugates

System in two realizations (`HodgeSystem`). Suppose a subsystem of it also
behaves well for de Rham under every conjugation at the anchor point.
Then, after refinement, it can be realized as a subsystem consistently
in all three realizations.

As usual this file includes assembly interface (not assuming it for final
results). Uses and adapts earlier work throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Panel

local notation "η" => algebraMap ℚ ℂ

/-- Realized by a monomorphism. `S` is in complexified coordinates. -/
def RealizedByMono (X : Panel p H n) (S : Submodule ℂ (n → ℂ)) : Prop :=
  ∃ (r : Type) (_ : DecidableEq r) (_ : Fintype r)
    (Y : Panel p H r) (i : Y.Map X), i.Mono ∧ (i.β.map η).mulVecLin.range = S

variable {X : Panel p H n} {Y : Panel p H m}

lemma RealizedByMono.pull {S} (h : X.RealizedByMono S) (f : Pass J H) : (X.pull f).RealizedByMono S := by
  obtain ⟨_,_,_,_,i,hi,rfl⟩ := h
  exact ⟨_,_,_,_,i.pull f,(i.pull_mono f).mpr hi,rfl⟩

/-- As `Groups.RSys.subquotient_iff_relation`, using existence of the actual
monomorphism (framed). -/
lemma sq_of_relation {S : Submodule ℂ (m ⊕ n → ℂ)}
    (h : (Y.sum X).RealizedByMono S)
    (h₁ : (SetLike.coe S).InjOn (matFst m n ℂ).mulVec)
    (h₂ : S.map (matSnd m n ℂ).mulVecLin = ⊤) :
    X.SQ Y := by
  obtain ⟨_,_,_,_,i,hi,rfl⟩ := h
  refine ⟨_,_,_,_,(Map.fst ..).comp i,(Map.snd ..).comp i,?_,?_⟩
  · unfold HodgeSystem.Map.Mono
    apply (injective_mulVec_map_iff _ η).mp
    rw [Map.comp_β, Map.fst_β, Matrix.map_mul, map_matFst]
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi.map η (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)
  · unfold HodgeSystem.Map.Epi
    apply (surjective_mulVec_map_iff _ η).mp
    rwa [Map.comp_β, Map.snd_β, Matrix.map_mul, map_matSnd, ← mat_range_eq_top,
      mat_range_mul]

end Panel

class ConjugateSubspaces : Prop where
  realizedByMono {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
      {n : Type} [DecidableEq n] [Fintype n] {X : Panel p D n}
      (hX : Continuous (fun t => (X.P t).val))
      {S : Submodule ℂ (n → ℂ)}
      (hS : X.IsSub S)
      (h : ∀ (t : D.Mark) (σ : GalC), (∀ a, σ (D.loc D.zero a) = D.loc t a) →
        glSub (X.P t * (twist σ (X.P D.zero))⁻¹) S = S) :
    ∃ (D' : Desk K) (e : D ≤ D'), (X.pull (Desk.arrow e)).RealizedByMono S

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
