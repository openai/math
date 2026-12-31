module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Smooth
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Reorient

/-!
# Integrable unary terms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

open Filter TopologicalSpace

variable (K) in
abbrev VertexL1 := PlacePt K →₁[placeMeasure K] ℂ

variable (K) in
def degL1 : VertexL1 K →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂placeMeasure K
  map_add' f g := by
    rw [← integral_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)]
    exact integral_congr_ae (Lp.coeFn_add f g)
  map_smul' c f := by
    exact (integral_congr_ae (Lp.coeFn_smul c f)).trans (integral_smul c _)

def packL1 {A : Type} [AddCommGroup A] [Module ℂ A] (f : A → PlacePt K → ℂ)
    (hf : ∀ a, Integrable (f a) (placeMeasure K))
    (ha : ∀ a b, f (a+b) =ᵐ[placeMeasure K] f a + f b)
    (hs : ∀ (c : ℂ) a, f (c • a) =ᵐ[placeMeasure K] c • f a) :
    A →ₗ[ℂ] VertexL1 K where
  toFun a := (hf a).toL1 (f a)
  map_add' a b := Lp.ext <| ((hf _).coeFn_toL1.trans (ha ..)).trans
    ((Lp.coeFn_add ..).trans ((hf a).coeFn_toL1.add (hf b).coeFn_toL1)).symm
  map_smul' c a := Lp.ext <| ((hf _).coeFn_toL1.trans (hs ..)).trans
    ((Lp.coeFn_smul c _).trans ((hf a).coeFn_toL1.const_smul c)).symm

variable (K) in
def toVertexL1 : C_c(PlacePt K, ℂ) →ₗ[ℂ] VertexL1 K :=
  packL1 (fun f => f)
    (fun f => f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (fun _ _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)

lemma toVertexL1_ae (f) : toVertexL1 K f =ᵐ[placeMeasure K] f :=
  Integrable.coeFn_toL1 (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

lemma tendsto_smul_ae (r : TimeGroup K) :
    Tendsto (r • ·) (ae (placeMeasure K)) (ae (placeMeasure K)) :=
  (measurePreserving_smul r _).quasiMeasurePreserving.tendsto_ae

lemma toVertexL1_inj : Function.Injective (toVertexL1 K) := by
  intro f g e
  have he : f =ᵐ[placeMeasure K] g :=
    (toVertexL1_ae f).symm.trans (e.symm ▸ toVertexL1_ae g)
  ext1 x
  have ae : ∀ᵐ y ∂(placeProb K x.rational),
      ∀ n, f (denseSeq (TimeGroup K) n • y) = g (denseSeq (TimeGroup K) n • y) := by
    rw [← restrict_placeMeasure]
    exact ae_restrict_of_ae (ae_all_iff.mpr fun _ => he.comp_tendsto (tendsto_smul_ae _))
  obtain ⟨y,hy,hyx⟩ := (ae.and (placeProb_ae ..)).exists
  obtain ⟨z,rfl⟩ := (y.rational_eq x).mp hyx
  exact congrFun ((denseRange_denseSeq _).equalizer (g := fun r => f (r • y))
    (h := fun r => g (r • y)) (by fun_prop) (by fun_prop) (funext hy)) z

lemma toVertexL1_degree (f) : degL1 K (toVertexL1 K f) = deg K f :=
  integral_congr_ae (toVertexL1_ae f)

def turnL1 (r : TimeGroup K) : VertexL1 K →ₗ[ℂ] VertexL1 K :=
  scale r • Lp.compMeasurePreservingₗ ℂ _ (measurePreserving_smul r _)

lemma turnL1_ae (r) (f : VertexL1 K) :
    turnL1 r f =ᵐ[placeMeasure K] fun x => scale r • f (r • x) :=
  (Lp.coeFn_smul _ _).trans
    ((Lp.coeFn_compMeasurePreserving f (measurePreserving_smul r _)).const_smul (scale r))

lemma turnL1_degree (r) (f : VertexL1 K) :
    degL1 K (turnL1 r f) = scale r * degL1 K f := by
  refine (integral_congr_ae (turnL1_ae r f)).trans ?_
  rw [integral_smul, (measurePreserving_smul r _).integral_comp
    (Homeomorph.smul r).measurableEmbedding, Complex.real_smul]; rfl

lemma turnL1_cc (r f) :
    turnL1 r (toVertexL1 K f) = toVertexL1 K (turnC r f) := by
  apply Lp.ext
  refine (turnL1_ae ..).trans (EventuallyEq.trans ?_ (toVertexL1_ae _).symm)
  filter_upwards [(toVertexL1_ae f).comp_tendsto (tendsto_smul_ae r)] with x eq
  rw [turnC_apply]; exact congrArg (scale r • ·) eq

lemma turnL1_one (f : VertexL1 K) : turnL1 1 f = f :=
  Lp.ext ((turnL1_ae ..).trans (by simp))

lemma turnL1_mul (r s) (f : VertexL1 K) :
    turnL1 (r*s) f = turnL1 s (turnL1 r f) := by
  apply Lp.ext
  refine (turnL1_ae ..).trans (EventuallyEq.trans ?_ (turnL1_ae ..).symm)
  filter_upwards [(turnL1_ae r f).comp_tendsto (tendsto_smul_ae s)] with x eq
  simp only [Function.comp_apply] at eq
  rw [eq, scale_mul, mul_smul, mul_smul, smul_comm]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
