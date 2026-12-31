module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Weak
public import OAI.NumberTheory.Langlands.Param.FiniteDefs

/-!
# Prime retention for the rational input

Strengthens `ForwardZero`.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

variable (K) in
/-- Measurement request with prime retention; gives every good prime. -/
class Wanted : Prop where
  request (e : ClosureHom ℚ ℚ)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal ℚ)} :
    X.Simple → X.Geometric → ∀ s : Finset (FinPlace ℚ), (∀ v ∈ s, X.Good v) →
      let P := aut K e ι X
      P.Simple ∧ Satake ι X P ∧
        ∀ v ∈ s, (P.locFin v).Unramified ∧ P.gFrobRoots v = (X.gFrobRoots v).map ι

theorem Wanted.give (h : Wanted K) (e : ClosureHom ℚ ℚ)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal ℚ)} (hx : X.Simple) (hg : X.Geometric) :
    ∃ P : Param (ZF K e), P.Simple ∧ Satake ι X P ∧
      ∀ v, X.Good v → (P.locFin v).Unramified ∧ P.gFrobRoots v = (X.gFrobRoots v).map ι := by
  obtain ⟨simple, sat, -⟩ := h.request (ι := ι) e hx hg ∅ (by simp)
  refine ⟨_, simple, sat, fun v hv => ?_⟩
  exact (h.request (ι := ι) e hx hg {v} (by simpa)).2.2 v (by simp)

theorem Wanted.weak (h : Wanted K) : ForwardZero K := by
  constructor
  intro e _ _ ι _ hs hg _
  obtain ⟨P,h₁,h₂,-⟩ := h.give (ι := ι) e hs hg
  exact ⟨P,h₁,h₂⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
