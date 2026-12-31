module

public import OAI.NumberTheory.Langlands.HilbRep.PI.Highest
public import OAI.NumberTheory.Langlands.HilbRep.Corner
import OAI.NumberTheory.Langlands.HilbRep.PI.Capelli
import OAI.NumberTheory.Langlands.ProjBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transferring an identity via density on compacta

Matrix coefficients of an operator word can be computed by applying a
fixed continuous linear map to the group coefficient. Thus verifying
the identity on a dense family is enough.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] {K : Subgroup G}

def polyCoeff (K : Subgroup G) : Set C(G,ℂ) :=
  {f | ∃ (π : HilbRep G) (L : π →L[ℂ] ℂ) (x : π),
    Highest π K ∧ ∀ g, f g = L (π.ρ g x)}

def Rich (K : Subgroup G) : Prop :=
  Dense (Submodule.span ℂ (polyCoeff K) : Set C(G,ℂ))

private def coeff {π : HilbRep G} (L : π →L[ℂ] ℂ) : π →ₗ[ℂ] C(G,ℂ) where
  toFun x := ⟨_,L.continuous.comp (π.continuous_ρ x)⟩
  map_add' x y := ContinuousMap.ext fun g => by simp
  map_smul' z x := ContinuousMap.ext fun g => by simp

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace K]

private theorem regular [MeasurableSpace K] [BorelSpace K] (τ : UDual K) :
    ∃ e : C(G,ℂ) →L[ℂ] C(G,ℂ), ∀ f g,
      e f g = ∫ k, τ.projWeight k • f (g * (k : G)) ∂haarProb K := by
  let w (f : C(G,ℂ)) (g : G) (k : K) := τ.projWeight k • f (g * (k:G))
  have hi f g : Integrable (w f g) (haarProb K) :=
    (τ.continuous_projWeight.smul (f.continuous.comp
      (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (fun p : C(G,ℂ) × G => ∫ k, w p.1 p.2 k ∂haarProb K) := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support isCompact_univ ?_ (by simp)
    exact ((τ.continuous_projWeight.comp continuous_snd).smul (continuous_fst.fst.eval
      (continuous_fst.snd.mul (continuous_subtype_val.comp continuous_snd)))).continuousOn
  let e (f : C(G,ℂ)) : C(G,ℂ) :=
    ⟨_,hc.comp (continuous_const (y := f) |>.prodMk continuous_id)⟩
  refine ⟨{
    toFun := e
    cont := ContinuousMap.continuous_of_continuous_uncurry e hc
    map_add' := ?_
    map_smul' := ?_ }, fun _ _ => rfl⟩
  · intro f f'
    ext g
    change (∫ k, w (f + f') g k ∂haarProb K) =
      (∫ k, w f g k ∂haarProb K) + (∫ k, w f' g k ∂haarProb K)
    rw [← integral_add (hi ..) (hi ..)]
    simp [w,mul_add]
  · intro z f
    ext g
    change (∫ k, w (z • f) g k ∂haarProb K) =
      z • (∫ k, w f g k ∂haarProb K)
    rw [← integral_smul]
    simp [w,mul_left_comm]

private theorem regular_word (τ : UDual K) {d : ℕ} (g h : Fin d → G) :
    ∃ T : C(G,ℂ) →L[ℂ] C(G,ℂ),
      ∀ (π : HilbRep G) (L : π →L[ℂ] ℂ) x,
        coeff L (word π τ g h x) = T (coeff L x) := by
  borelize (↥K)
  obtain ⟨e,he⟩ := regular τ
  let t (k : G) : C(G,ℂ) →L[ℂ] C(G,ℂ) :=
    ContinuousMap.compCLM ℂ ℂ ⟨fun y => y*k,continuous_id.mul continuous_const⟩
  refine ⟨capelli (fun i => e * t (g i) * e) (t ∘ h), ?_⟩
  intro π L
  let r (a : π →L[ℂ] π) (b : C(G,ℂ) →L[ℂ] C(G,ℂ)) :=
    ∀ x, coeff L (a x) = b (coeff L x)
  have c : Closed r := {
    one := fun _ => rfl
    add := by unfold r; intros; simp [*]
    smul := by unfold r; intros; simp [*]
    mul := by unfold r; intros; simp [*] }
  have ht k : r (π.ρ k) (t k) :=
    fun x => ContinuousMap.ext fun y => congrArg L (π.ρ_mul y k x).symm
  have hp : r ((π.res K).proj τ) e := by
    intro x
    apply ContinuousMap.ext
    intro y
    rw [he]
    refine ((π.res K).map_compactOp τ.continuous_projWeight x (L ∘L π.ρ y)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    exact congrArg (fun z => τ.projWeight k • L z) (π.ρ_mul y _ x).symm
  exact c.capelli (fun i => c.mul (c.mul hp (ht (g i))) hp) (fun i => ht (h i))

theorem Rich.word_zero (hK : Rich K) (π : HilbRep G) (τ : UDual K)
    (g h : Fin (degree τ) → G) : word π τ g h = 0 := by
  obtain ⟨T,hT⟩ := regular_word τ g h
  have ht : T = 0 := by
    refine ContinuousLinearMap.ext_on hK ?_
    rintro f ⟨ρ,L,x,hp,hf⟩
    have : f = coeff L x := ContinuousMap.ext hf
    rw [this,← hT,hp.word_zero]
    exact map_zero _
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [zero_apply, inner_zero_right, ← π.ρ_one (word π τ g h x)]
  change (coeff (innerSL ℂ y) _ 1) = 0
  rw [hT,ht]; rfl

theorem Rich.corner (hK : Rich K) (π : HilbRep G) (τ : UDual K) :
    Corner π ((π.res K).proj τ) where
  idem := (π.res K).proj_proj τ
  comm z hz :=
    have h : (π.res K).Intertwines (π.res K) z := fun _ => DFunLike.congr_fun (hz _).eq
    ContinuousLinearMap.ext (h.proj τ)
  identity := ⟨_,hK.word_zero π τ⟩

end OAI.NumberTheory.Langlands.HilbRep.PI
