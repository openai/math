module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaLaws

/-!
# Recovery and change of cost from boundary law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
universe u

section
variable {ι : Type} {X : Type u} [MetricSpace X] {B C : Form X}
    {M : Mesh ι} {f k : ι → ℂ → X} {L R : ℝ≥0}

lemma BoundaryDependence.of_fits (hf : M.Fits f) (hk : M.Fits k)
    (hb : ∀ e ∈ M.rim, ∀ t ∈ Icc (0 : ℝ) 1, f e.1 (M.side e t) = k e.1 (M.side e t)) :
    BoundaryDependence B C M f k :=
  ⟨hb, fun _ he =>
    ⟨id, isometry_id, fun _ _ _ _ => .of_forall fun _ => rfl,
      fun _ _ _ _ => .of_forall fun _ => rfl, fun _ ht => ⟨hf he _ ht,hk he _ ht⟩⟩⟩

lemma signed_const [Dry.{u}] (h : B.Local) (M : Mesh ι) (x : X) :
    signed B M (fun _ _ => x) = 0 := by
  have z : B.total (fun _ => x) patch = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [beta_le h (f := fun _ => x)
      ⟨_,(LipschitzWith.const x).lipschitzOnWith⟩] with z hz
    rw [Dry.zero _ _ 1 one_ne_zero (.of_forall fun _ => rfl)] at hz
    exact abs_nonpos_iff.mp hz
  simp [signed, z]

variable [Finite ι] [WSpace X] [Space X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [Hoop.{u}]

lemma signed_closed [Dry.{u}] (h : B.Valid) (h' : C.Valid)
    (hc : M.Closed) (hf : FaceLip L f) (hm : M.Fits f) :
    signed B M f = signed C M f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have eq := Hoop.law h h' hf (k := fun _ _ => x)
    (fun _ => (LipschitzWith.const x).lipschitzOnWith)
    (BoundaryDependence.of_fits hm (fun _ _ _ _ => rfl) (fun e he => (hc.notMem e he).elim))
  simpa [signed_const h.toLocal, signed_const h'.toLocal] using eq

lemma mesh_change (h : B.Valid) (h' : C.Valid)
    (hf : FaceLip L f) (hk : FaceLip R k) (hb : BoundaryDependence B C M f k) (g) :
    B.meshJ M g f - B.meshJ M g k = C.meshJ M g f - C.meshJ M g k := by
  simp only [mesh_eq]
  linarith [Hoop.law h h' hf hk hb]

end

theorem BoundaryRecovery.of_prerequisites [Hoop.{u}] [Dry.{u}] [CuspComparison.{u}]
    [Letters.{u}] [Mint.{u}] [SurfaceValidity.{u}] : BoundaryRecovery.{u} where
  coin {X} _ _ _ _ _ _ _ {B} h := by
    obtain ⟨C,hC⟩ := minted X
    refine ⟨h.toLocal,⟨(as_faces h.toLocal).bound,?_⟩⟩
    intro _ _ _ _ _ _ M _ _ hp F f _ hf hF
    change signed B M f = _
    rw [signed_closed h (SurfaceValidity.valid hC) hp.closed hf ((hp.fits.comp F).congr hF)]
    exact hC.closed hp F hf hF

theorem SignedPieces.of_prerequisites [Hoop.{u}] [CuspComparison.{u}] [Letters.{u}] [MeshGluing.Principle.{u}]
    [Mint.{u}] : SignedPieces.{u} where
  wraps X := {
    closed := by
      intro _ _ _ _ _ _ _ M _ _ hp F _ hf
      obtain ⟨B,h⟩ := minted X
      refine ⟨(MeshGluing.Principle.law hp hp hf (F := F) (G := F)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)).finite, ?_⟩
      change |_ - MeshGluing.charge _ _| ≤ _
      rw [← h.closed hp F hf (fun _ _ _ => rfl)]
      exact signed_bound h.toLocal M hf
    piece := by
      intro B h _ _ M f _ hf
      refine ⟨signed_bound h.toLocal M hf, ?_, fun _ => mesh_eq ..⟩
      unfold signed
      rw [← tsum_neg]
      refine tsum_congr fun i => ?_
      cases e : M.neg i <;> simp [Mesh.sign,e]
    change := by
      intro _ _ h h' _ _ _ g _ _ _ _ hf hk hm hn hb
      exact mesh_change h h' hf hk (BoundaryDependence.of_fits hm hn hb) g
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
