module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.DiscriminantBound

/-!
# Budgets in backdrops
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve Analysis.Langlands.Energy LieQuotient

/-- Mesh budget over a fixed Lie base, optionally refined by an Artin read. -/
structure StageBudget {B : Base} {T : Tower B} (q : LieQuotient T.K) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  mesh (c : Backdrop T) (h : q ≤ c.q) :
    MeshLaw c.sky.energy (projOfLE h) C
  artin (c : Backdrop T) (h : q ≤ c.q) (F : GField) (hf : LieQuotient.artin T.K F ≤ c.q) :
    MeshArtinLaw c.sky.energy (projOfLE h) (toArtin hf) (PNT.logRD F) C

theorem StageBudget.mono {B : Base} {T : Tower B} {q : LieQuotient T.K} {C C' : ℝ}
    (h : StageBudget q C) (hle : C ≤ C') : StageBudget q C' where
  one_le := h.one_le.trans hle
  mesh c hc := ⟨fun hg ↦ ((h.mesh c hc).budget hg).mono le_rfl hle⟩
  artin c hc F hf := ⟨fun hg ↦ ((h.artin c hc F hf).budget hg).mono le_rfl hle⟩

/-- Stage budget theorem interface. -/
class HaveStageBudget : Prop extends GeometryAPI, HaveMesh where
  stageBudget {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K) :
    ∃ C, StageBudget q C

export HaveStageBudget (stageBudget)

end OAI.NumberTheory.Langlands.GaloisReciprocity
