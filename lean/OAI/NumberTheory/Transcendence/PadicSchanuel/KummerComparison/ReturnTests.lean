module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Recording
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Ultralimit

/-!
# Return tests for recorded families

An analytic disc through a target provides a return test whose acceptable points
are prescribed relabelings of the source. Refined-index estimates make the test
uniform over families of discs. The quantitative bounds use the return estimates
in `Schanuel.PathProfiles`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementData

open Filter Metric MeasureTheory OAI.NumberTheory.Transcendence.Schanuel
open CAT OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Presentation Leakage OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet Topology

section

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → Sort*} [∀ i, Nonempty (A i)]
  {P Q : ∀ i, A i → Prop}

lemma uniform (h : ∀ z : ∀ i, A i, ∀ᶠ i in u, Q i (z i)) :
    ∀ᶠ i in u, ∀ a, Q i a := by
  filter_upwards [h fun i => Classical.epsilon (fun a => ¬ Q i a)] with i hi a
  exact of_not_not fun ha => Classical.epsilon_spec (p := fun a => ¬ Q i a) ⟨a,ha⟩ hi

lemma uniform_map (h : ∀ z : ∀ i, A i,
    (∀ᶠ i in u, P i (z i)) → ∀ᶠ i in u, Q i (z i)) :
    ∀ᶠ i in u, ∀ a, P i a → Q i a :=
  uniform fun z => Ultrafilter.eventually_imp.mpr (h z)

end

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}
variable {s : MeasurementStage j} (b : MeasurementData s) [Recenter.Laws]

variable (X : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]

def HasHolomorphicRecordings (U : ℝ) (c : (s.f.I → ClosedUnitDisc) → LimitState s.batch (fun i => X (s.f.n i))) : Prop :=
  ∃ f : ∀ i, ℂ → StateLimit (b.engine i) ((bandRack X).post j.plan (s.f.n i)),
    (∀ i, WHolo (f i) (closedBall 0 1)) ∧
    ∀ z, b.RecordsWithin X U (c z) (fun i => f i (z i))

variable {x x' : LimitState s.batch (fun i => X (s.f.n i))}
  {U : ℝ} {c : (s.f.I → ClosedUnitDisc) → LimitState s.batch (fun i => X (s.f.n i))}

lemma hasHolomorphicRecordings_of_disc (h : Disc c) : b.HasHolomorphicRecordings X 1 c := by
  obtain ⟨f,h,g,r⟩ := h
  refine ⟨fun i z => b.disk X i (f i z), fun i => ?_, fun z =>
    b.recordsWithin_of_disk X (.of_forall fun i => g i _ (z i).2) (r z)⟩
  exact ((b.T i).wholo_record (h i) (g i)).map (PreservesInterpolation.wMap_run _)

lemma hasHolomorphicRecordings_const (h : x.Band 0 U) : b.HasHolomorphicRecordings X U (fun _ => x) := by
  obtain ⟨y,hy⟩ := b.exists_recordsWithin X h
  exact ⟨fun i _ => y i, fun i => WHolo.const _ _, fun _ => hy⟩

variable {b X}

lemma HasHolomorphicRecordings.relabel (h : b.HasHolomorphicRecordings X U c) {e : ∀ i, Equiv.Perm (X (s.f.n i))}
    (he : s.batch.QuasiAdditiveEquiv e) :
    b.HasHolomorphicRecordings X U (fun z => (c z).relabel e) := by
  obtain ⟨f,h,r⟩ := h
  exact ⟨_, fun i => (h i).map (PreservesInterpolation.wMap_run _), fun z => (r z).relabel X he⟩

lemma HasHolomorphicRecordings.mono (h : b.HasHolomorphicRecordings X U c) {U' : ℝ} (hu : U ≤ U') :
    b.HasHolomorphicRecordings X U' c := by
  obtain ⟨f,h,r⟩ := h
  exact ⟨_,h,fun z => (r z).mono hu⟩

variable (b X)

/-- A macro return test from x to x'. -/
def ReturnTest (U : ℝ) (x x' : LimitState s.batch (fun i => X (s.f.n i)))
    (m : ∀ i, Mask ((bandRack X).post j.plan (s.f.n i))) (ω : ℝ) : Prop :=
  (∀ᶠ i in s.f.V, OAI.Analysis.Harmonic.circleMeasure.real (m i).goodᶜ ≤ ω) ∧
    ∃ c, b.HasHolomorphicRecordings X U c ∧ c 0 = x' ∧
      ∀ z : s.f.I → Circle, (∀ᶠ i in s.f.V, z i ∈ (m i).good) →
      ∃ e : ∀ i, Equiv.Perm (X (s.f.n i)), s.batch.QuasiAdditiveEquiv e ∧ c (rim z) = x.relabel e ∧
        ∀ᶠ i in s.f.V, (m i).perm (z i) =
          fun a => Equiv.arrowCongr (.refl (OAI.NumberTheory.Transcendence.Schanuel.Calibration.Site a)) (e i)

/-- Parameters chosen uniformly, before all the return masks. -/
structure Screen (U η t T B ζ τ : ℝ) : Prop where
  quotas : ErrorBudget η t T (B*2) ζ τ τ
  short : ∀ ⦃x y⦄, b.RecordsWithin X U x y → ∀ᶠ i in s.f.V,
    tailNorm (StateLimit.cold _ _) (y i) t ≤ η/2
  deep : ∀ ⦃x y⦄, b.RecordsWithin X U x y → ∀ᶠ i in s.f.V,
    tailNorm (StateLimit.cold _ _) (y i) T ≤ ζ/2
  liftSuccess : ∀ ⦃x y x' y' m⦄, b.RecordsWithin X U x y → b.RecordsWithin X U x' y' → b.ReturnTest X U x x' m τ →
    ∀ᶠ i in s.f.V, (m i).LiftSuccess (y i) (y' i) B (τ/2) τ

theorem screening
    (wX : ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W)
    (U η : ℝ) (hη : 0 < η) :
    ∃ t T B ζ τ, b.Screen X U η t T B ζ τ := by
  obtain ⟨C,hC⟩ := b.exists_dist_le_of_recordsWithin X wX U
  let B := max (C+C) 1
  have pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨t,ht,short⟩ := b.exists_tailNorm_le_of_recordsWithin X wX U _ (half_pos hη)
  obtain ⟨ζ,hζ,q⟩ := exists_errorBudget hη ht
  obtain ⟨T,hT,deep⟩ := b.exists_tailNorm_le_of_recordsWithin X wX U _ (half_pos hζ)
  obtain ⟨τ,hτ,q⟩ := q T hT (B*2) (by positivity)
  refine ⟨_,_,_,_,_,q,short,deep,?_⟩
  rintro x y x' y' m hx hx' ⟨bad,c,⟨f,hf,r⟩,rfl,exits⟩
  have start : ∀ᶠ i in s.f.V, dist (f i 0) (y' i) ≤ τ/2 :=
    ((r 0).close hx').eventually (ge_mem_nhds (half_pos hτ))
  have radius : ∀ᶠ i in s.f.V, ∀ z : Circle, dist (f i z) (y i) ≤ B := by
    apply uniform
    intro z
    filter_upwards [hC (r (rim z)), hC hx] with i a b
    exact (dist_triangle_right ..).trans ((add_le_add a b).trans (le_max_left ..))
  have visit : ∀ᶠ i in s.f.V, ∀ z ∈ (m i).good,
      dist (f i z) (run (MatrixIso.perm ((m i).perm z)) (y i)) ≤ τ/2 := by
    apply uniform_map
    intro z good
    obtain ⟨e,he,hz,hp⟩ := exits z good
    have h := r (rim z)
    rw [hz] at h
    filter_upwards [hp, (h.close (hx.relabel X he)).eventually
      (ge_mem_nhds (half_pos hτ))] with i eq d
    rw [eq]
    exact d
  filter_upwards [bad, start, radius, visit] with i w a d v
  let u := ContinuousMap.mk _ ((hf i).continuousOn.comp_continuous
    (continuous_subtype_val (p := fun z : ℂ => z ∈ sphere 0 1))
    (fun z => sphere_subset_closedBall z.property))
  have eq : wCenter u = f i 0 :=
    (hf i).center _ ⟨continuousOn_id,differentiableOn_id⟩ (fun _ h => h) _ (fun _ => rfl)
  exact ⟨_, ⟨w,u,eq.symm ▸ a,d,v⟩, fun _ _ => (UL.lim_rep (y i)).run _⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementData
