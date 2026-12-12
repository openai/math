module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.InvariantVector
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremB
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Actual
import OAI.NumberTheory.Transcendence.Groups.VecDescent

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix Groups Deep Arith.Local

private lemma detect {n : Type} [DecidableEq n] [Fintype n] {K : Type*} [Field K] [Algebra ℚ K]
    (f : K →+* ℂ) {M : GL n K} {N : GL n ℂ}
    (h : GeneralLinearGroup.map f M = N)
    (v w : n → ℚ) :
    M.val *ᵥ vecMap (algebraMap ℚ K) v = vecMap (algebraMap ℚ K) w ↔
    N.val *ᵥ vecMap (algebraMap ℚ ℂ) v = vecMap (algebraMap ℚ ℂ) w := by
  rw [← h, ← (vecMap_injective f).eq_iff, vecMap_mulVec, vecMap_vecMap, vecMap_vecMap,
    Subsingleton.elim (f.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  rfl

theorem InvariantVectorComparison.assemblyStep
    (hb : TheoremB) [AbsoluteComparison] (a : ActualSystems.Theorem) :
    InvariantVectorComparison := by
  intro n _ _ V hV p v hv
  have h := (a comparisonPP).realizations V hV
  obtain ⟨hr, he⟩ := hb V hV p _ (isRationalPoint_vecMap v)
    (fun σ => (detect _ (h.etale.map_rhoAdic p σ) v v).mp (hv σ))
  obtain ⟨w, hw⟩ := isRationalPoint_vec_iff.mp hr
  exact ⟨w, hw.symm, fun ι => (detect _ (h.map_ppD p ι) v w).mpr ((he ι).trans hw.symm)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.B
