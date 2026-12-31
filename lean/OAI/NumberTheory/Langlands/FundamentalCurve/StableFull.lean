module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Reverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence
import OAI.NumberTheory.Langlands.ED.Scalar.Space
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Principal
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelPrice

/-!
# Stable vectors are exactly height vectors
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Forms Sites _root_.CategoryTheory ArithmeticIntersections Arith ED Mix

section
variable [Division] (k : Type) [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
open scoped Matrix

lemma canFrame [Points.FrameSurj k] : CanFrame k := by
  intro S h hs p
  refine Phi.exists_frame h.isFlatRing (fun {A} f hf => ?_) p
  obtain ⟨g, e⟩ := hf.section_of_fppfClosed hs.fppfClosed
  exact ⟨_, congrArg Quiver.Hom.unop e⟩

lemma phiAmp [Division.Laws] [Points.FramePull k] : PhiAmp k := by
  intro A p n
  rw [Framed.amp, Framed.phi_pull, ← map_nsmul]
  congr 1
  funext u
  simp [Matrix.vecMul, dotProduct, Division.mulRow]

end

namespace Tower

open Level
variable [Division] [HeightAPI] {B : Base} [B.R.NeutralTensor] {T : Tower B}

lemma HeightSetup.inclusion_embed (h : T.HeightSetup) (L : T.Level)
    (hi : L.stageHeight false ≤ L.height) :
    ∃ i : L.stageHeight false →ₗᵢ[ℂ] L.height,
      ∀ z x, L.heightRep.ρ z (i x) = i ((L.stageRep false).ρ z x) := by
  let i : L.stageHeight false →ₗᵢ[ℂ] L.height := ⟨Submodule.inclusion hi, fun _ => rfl⟩
  exact ⟨i, fun z x => Subtype.ext (h.rep_eq_any_stage L false z (i x) x rfl)⟩

lemma HeightSetup.embed (h : T.HeightSetup) (q : LieQuotient T.K) :
    ∃ i : (T.motion q).height B.heightScalar false →ₗᵢ[ℂ] (lie q).height,
      ∀ z x, (lie q).heightRep.ρ z (i x) =
        i (((T.motion q).heightRep B.heightScalar false).ρ z x) := by
  have hq := h.stage_le (le_refl (lie q)) (Bool.le_true false)
  exact h.inclusion_embed (lie q) hq

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [Algebra K0 B.k] [Points B.k]
  [Points.HeightAPI B.k] [Points.FramesAPI B.k] [Division.Laws] [PencilExtension.{0}]
  [Framed.FlatProductLaw] [DeviationAPI] [RelAPI] [Mix.LandsAPI]
  [VerticalAPI] [RunnerAPI] [BesselAPI] [FocusAPI] [HaveAtlas]
  [HaveShadow] [HaveWireTransition] [Division.UnaryLaw] [Points.AccessAPI B.k]
  [HaveDiffuse] [HavePricing] [HorizontalAPI] [TowerAPI]
  [BasedLiftAPI false] [BasedTestAPI] [BasedUniqueAPI]
  [Points.FrameSurj B.k] [Points.FramePull B.k]
  [∀ L : T.Level, L.Running] [∀ L : T.Level, L.HasToSt]

public theorem stableHeight (h : T.HeightSetup)
    (compat : ∀ a, B.scalar a = B.R.kEnd (algebraMap K0 B.k a)) (ctrl : T.KernelControl) :
    ∀ L : T.Level, L.StableHeight := by
  have valid := (h.setup .full false).scalar
  have hfull := fullness (fun L => L.priced) (canFrame _) (phiAmp _) ctrl
    valid compat valid.isHeight
  have : ∀ L : T.Level, L.Stable := fun L => stable L L.priced
  have := coherentSt (T := T) (fun L => L.priced)
  exact stableHeight_of_fullness hfull h.coherentHeight h.embed
