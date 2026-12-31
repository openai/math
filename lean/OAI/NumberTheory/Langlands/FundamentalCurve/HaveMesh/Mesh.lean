module

public import OAI.Analysis.Langlands.Energy.MeshAPI
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec

/-!
# Mesh cost consequence, uniform in finer straight levels
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Analysis.Langlands.Energy Function

/-- Energy bounds uniform beyond a fixed base quotient. -/
class HaveMesh : Prop where
  costs {B : Base} [B.Valid] {T : Tower B} [T.Valid]
      {G₀ : Type} [Group G₀] [TopologicalSpace G₀] [IsCompactLie G₀]
      [MeasurableSpace G₀] [BorelSpace G₀]
      (q : T.K →ₜ* G₀) (hq : Surjective q) (a : ℝ) :
    ∃ A C : ℝ, a ≤ A ∧ 0 ≤ C ∧
      ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
        [MeasurableSpace G] [BorelSpace G]
        {m : PrimeMotion B.P G} {π : T.K →ₜ* G} (p : G →ₜ* G₀),
        m.IsLevel → T.Proj m (TimeGroup.map π) → p.comp π = q →
          MeshCosts (fun f => modeEnergy m.retainedᶜ m.law f.signal)
            (lieWave m.retainedᶜ m.law).Ω p A C

variable [HaveMesh] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

/-- Costs uniform over all finer Lie levels of the tower. -/
theorem HaveMesh.lie (q : LieQuotient T.K) (a : ℝ) :
    ∃ A C : ℝ, a ≤ A ∧ 0 ≤ C ∧ ∀ {r} (h : q ≤ r),
      MeshCosts (fun f => modeEnergy (T.motion r).retainedᶜ (T.motion r).law f.signal)
        (Wave.omega r.G) (LieQuotient.projOfLE h) A C := by
  obtain ⟨A, C, ha, hc, H⟩ := HaveMesh.costs q.proj q.proj_surjective a
  exact ⟨A, C, ha, hc, fun {r} h => H _ (Tower.Valid.level r) (T.proj_motion r)
    (DFunLike.ext _ _ (LieQuotient.projOfLE_proj h))⟩

/-- Box costs in particular at each Lie level. -/
theorem HaveMesh.box_lie (q : LieQuotient T.K) :
    BoxLaw (fun f => modeEnergy (T.motion q).retainedᶜ (T.motion q).law f.signal)
      (ContinuousMonoidHom.id q.G) := by
  obtain ⟨_, _, -, -, H⟩ := HaveMesh.costs q.proj q.proj_surjective 0
  exact (H (.id _) (Tower.Valid.level q) (T.proj_motion q) rfl).box

end OAI.NumberTheory.Langlands.FundamentalCurve
