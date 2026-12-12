module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.UltralimitTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.MaskRestriction

/-!
# Hole costs on replicas and dew on condensers

Just transfer of structure, using C statements `SweepEstimates`, `Spring`.
For arbitrary ultrafilters we give a W instance by explicit parameter,
and show it exists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceEnergy SurfaceMetric Filter Topology

namespace WireLimit

attribute [local instance] c_fact

variable {ι : Type} {R : ι → Type 1} [∀ i, GateSystem (R i)]
variable (D : WireLimit R)
variable [∀ i A, Space (D.X i A)] [∀ i A, WSpace (D.X i A)]

/-- W compatibility at each Lake register. -/
def FieldRecovery [∀ A, WSpace (D.Lake A)] : Prop :=
  ∀ A, letI := show WSpace (UL D.U (D.base A)) from (inferInstanceAs (WSpace (D.Lake A)))
       Agrees D.U (D.base A)

lemma dew_free [UL.Free D.U] : D.FieldRecovery :=
  fun _ => agrees_free _ _

variable [∀ i A, CompleteSpace (D.X i A)] [∀ i A, DiskSpace (D.X i A)]
variable [SweepEstimates.{0,1}]

lemma exists_dew : ∃ _ : ∀ A, WSpace (D.Lake A), D.FieldRecovery :=
  ⟨fun A => (SweepEstimates.up _ (D.base A)).agrees.choose,
    fun A => (SweepEstimates.up _ (D.base A)).agrees.choose_spec⟩

lemma complete (A : D.Reg) : CompleteSpace (D.Lake A) :=
  (SweepEstimates.up _ _).complete

variable {D}

lemma FieldRecovery.disk [∀ A, WSpace (D.Lake A)] (h : D.FieldRecovery) (A : D.Reg) : DiskSpace (D.Lake A) :=
  letI := show WSpace (UL D.U (D.base A)) from inferInstanceAs (WSpace (D.Lake A))
  (SweepEstimates.up _ _).disk (h A)

lemma FieldRecovery.wet [∀ A, WSpace (D.Lake A)] (h : D.FieldRecovery) [∀ i, PreservesInterpolation (D.X i)] : PreservesInterpolation D.Lake :=
  letI : ∀ A, WSpace (D.Pool A) := fun A => inferInstanceAs (WSpace (D.Lake A))
  wet_tangent h

variable [Spring.{1,1}] [∀ i A, PureSpace (D.X i A)]

omit [SweepEstimates.{0,1}] in
lemma stage_pure (A : D.Reg) (i : ι) : PureSpace (D.Stage i A) :=
  Spring.pure Zoom.wMap_val (inv_pos.mpr (D.c_pos i)) fun x y => by
    rw [Zoom.dist_def, inv_mul_cancel_left₀ (D.c_pos i).ne']

lemma FieldRecovery.pure [∀ A, WSpace (D.Lake A)] (h : D.FieldRecovery) (A : D.Reg) :
    PureSpace (D.Lake A) :=
  haveI : ∀ i, PureSpace (D.Stage i A) := stage_pure A
  letI := show WSpace (UL D.U (D.base A)) from (inferInstanceAs (WSpace (D.Lake A)))
  (SweepEstimates.up _ _).pure (h A)

instance [UL.Free D.U] (A : D.Reg) : PureSpace (D.Lake A) :=
  D.dew_free.pure A

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
variable {K : Type} [Finite K] {P : K → Port S} {A : D.Reg}

lemma FieldRecovery.lim_fee [∀ A, WSpace (D.Lake A)] (h : D.FieldRecovery)
    (hP : Legal P) {x : ∀ i, K → D.X i (A.obj i)} {p : K → D.Lake A}
    (l : ∀ k, D.Lim (fun i => x i k) (p k)) :
    Tendsto (fun i => (D.c i : ℝ)^2 * fee P (x i)) D.U (𝓝 (fee P p)) := by
  have : ∀ i, PureSpace (D.Stage i A) := stage_pure A
  let := show WSpace (UL D.U (D.base A)) from inferInstanceAs (WSpace (D.Lake A))
  refine ((SweepEstimates.up _ _).fee_lim (h A) hP (a := fun i => Zoom.mk ∘ x i) l).congr fun i => ?_
  have : Nonempty (D.Stage i A) := ⟨D.base A i⟩
  have : Nonempty (D.X i (A.obj i)) := ⟨A.o i⟩
  exact Spring.scale Zoom.wMap_mk (fun _ _ => rfl) hP _

lemma lim_fee [UL.Free D.U]
    (hP : Legal P) {x : ∀ i, K → D.X i (A.obj i)} {p : K → D.Lake A}
    (l : ∀ k, D.Lim (fun i => x i k) (p k)) :
    Tendsto (fun i => (D.c i : ℝ)^2 * fee P (x i)) D.U (𝓝 (fee P p)) :=
  D.dew_free.lim_fee hP l

end WireLimit

namespace Reel
variable [SweepEstimates.{0,1}] [Spring.{1,1}]

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X]
variable [∀ A, CompleteSpace (X A)] [∀ A, DiskSpace (X A)] [∀ A, PureSpace (X A)]

instance (A : Reel R) : PureSpace (Rep X A) := by
  let f : Rep X A → (mist X).Lake (A.idx X) := fun x => x.val
  exact Spring.pure (show WMap f from wMap_val) zero_lt_one fun x y => (one_mul _).symm
end Reel

instance {R : Type 1} [GateSystem R] {S : Mask R} (A : Deck S) {X : R → Type*}
    [MetricSpace (X A.val)] [Space (X A.val)] [WSpace (X A.val)] [PureSpace (X A.val)] :
    PureSpace (Deck.troupe S X A) := inferInstanceAs (PureSpace (X A.val))

end OAI.NumberTheory.Transcendence.PeriodBounds
