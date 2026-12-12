module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts

/-!
# Using additivity in the degree rule

For costs (§C *Arithmetic estimates*).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

variable [Course.{u}]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]

/-- Additivity under disjoint union. -/
theorem bunch {ι : Type} [Finite ι] {T : ι → Type}
    [∀ i, TopologicalSpace (T i)] [∀ i, ChartedSpace ℂ (T i)]
    [∀ i, IsSurface (T i)] [∀ i, CompactSpace (T i)]
    {p : ∀ i, T i → S} (hp : ∀ i, Hol (p i))
    (hb : Function.Bijective fun x : Sigma T => p x.1 x.2)
    {f : S → X} (hf : Hold f) :
    cost f = ∑' i, cost (f ∘ p i) := by
  symm
  suffices h : _ = ((1 : ℕ) : ℝ≥0∞) * cost f by simpa using h
  refine Course.many hp (Eventually.of_forall ?_) hf
  intro x
  obtain ⟨⟨j, y⟩, rfl⟩ := hb.surjective x
  dsimp
  have ij {i} {z : T i} (h : p i z = p j y) :
      (⟨i, z⟩ : Sigma T) = ⟨j, y⟩ := hb.injective h
  have one : p j ⁻¹' {p j y} = {y} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr rfl)
    simpa using ij hz
  have none' (i) (h : i ≠ j) : p i ⁻¹' {p j y} = ∅ :=
    eq_empty_of_forall_notMem fun _ hz => h (congrArg Sigma.fst (ij hz))
  constructor
  · intro i
    obtain rfl | ne := eq_or_ne i j
    · rw [one]; exact finite_singleton _
    · rw [none' _ ne]; exact finite_empty
  rw [tsum_eq_single j, one, ncard_singleton]
  intro i h
  rw [none' i h, ncard_empty]

/-- Binary version of bunch. -/
theorem two
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] [CompactSpace U]
    {p : T → S} {q : U → S} (hp : Hol p) (hq : Hol q)
    (hb : Function.Bijective (Sum.elim p q))
    {f : S → X} (hf : Hold f) :
    cost f = cost (f ∘ p) + cost (f ∘ q) := by
  let V (b : Bool) := bif b then U else T
  let inst0 : ∀ b, TopologicalSpace (V b) :=
    Bool.rec (show TopologicalSpace T from inferInstance) (show TopologicalSpace U from inferInstance)
  let inst1 : ∀ b, ChartedSpace ℂ (V b) :=
    Bool.rec (show ChartedSpace ℂ T from inferInstance) (show ChartedSpace ℂ U from inferInstance)
  have inst2 : ∀ b, @IsSurface (V b) (inst0 b) (inst1 b) :=
    Bool.rec (inferInstance : IsSurface T) (inferInstance : IsSurface U)
  let inst3 : ∀ b, CompactSpace (V b) :=
    Bool.rec (show CompactSpace T from inferInstance) (show CompactSpace U from inferInstance)
  let r : ∀ b, V b → S := Bool.rec p q
  have hol : ∀ b, @Hol _ _ (inst0 b) (inst1 b) _ _ (r b) := Bool.rec hp hq
  have bij : Function.Bijective (fun x : Sigma V => r x.1 x.2) := by
    convert hb.comp (Equiv.sumEquivSigmaBool T U).symm.bijective using 1
    funext x
    rcases x with ⟨_|_, _⟩ <;> rfl
  exact (@bunch _ S _ _ _ _ X _ _ _ _ _ _ _ Bool _ V
    inst0 inst1 inst2 inst3 _ hol bij f hf).trans (tsum_bool _)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
