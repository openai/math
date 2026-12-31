module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelTower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition

/-! Skew projections of the full motion group. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections TimeGroup

variable {B : Base} (T : Tower B)
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Factorization through a skew transition from one of the chosen stages. -/
def Proj (m : PrimeMotion B.P G) (f : T.Z →ₜ* TimeGroup G) : Prop :=
  ∃ (q : LieQuotient T.K) (u : TimeGroup q.G →ₜ* TimeGroup G),
    (T.motion q).Transition m u ∧ u.comp (map q.proj) = f

lemma proj_motion (q : LieQuotient T.K) :
    T.Proj (T.motion q) (map q.proj) :=
  ⟨q, _, .id _, rfl⟩

variable {T} {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G}

lemma Proj.timePreserving (h : T.Proj m f) : TimePreserving f := by
  obtain ⟨_,_,hu,rfl⟩ := h
  exact hu.toTimePreserving.comp (.map _)

lemma Proj.trans (h : T.Proj m f) {n : PrimeMotion B.P H}
    {g : TimeGroup G →ₜ* TimeGroup H} (hg : m.Transition n g) :
    T.Proj n (g.comp f) := by
  obtain ⟨q,_,hu,rfl⟩ := h
  exact ⟨q, _, hg.comp hu, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
