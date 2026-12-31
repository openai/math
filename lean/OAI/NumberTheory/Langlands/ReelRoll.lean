module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import OAI.Analysis.Langlands.Age.Score.Compatible

/-!
# Spectral package throughout a reel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open LieQuotient

/-- Fixed-stage laws of energy, compatible in a compact group.
Uniform estimates are a separate `Prop`. -/
structure Roll (K : Type) [Group K] [TopologicalSpace K] where
  score (q : LieQuotient K) : Age.Score q.G
  valid (q) : (score q).Valid
  compatible {q r} (h : q ≤ r) :
    (score q).Compatible (score r) (projOfLE h) (projOfLE_surjective h)

namespace Reel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (S : Roll K) (k : ℕ)

abbrev score : Age.Score (C.G k) := S.score (C.q k)

abbrev baseScore : Age.Score C.base.G := S.score C.base

lemma score_valid : (C.score S k).Valid := S.valid _

lemma baseScore_valid : (C.baseScore S).Valid := S.valid _

lemma compatible :
    (C.baseScore S).Compatible (C.score S k) (C.tr k) (C.tr_surjective k) := S.compatible _

abbrev pull : Age C.base.G →ₗ[ℝ] Age (C.G k) :=
  Age.pullLinear (C.tr k) (C.tr_surjective k)

theorem Q_pull (f : Age C.base.G) :
    (C.score S k).Q (C.pull k f) = (C.baseScore S).Q f := (C.compatible S k).Q f

end Reel
end OAI.NumberTheory.Langlands
