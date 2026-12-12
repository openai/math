module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EquivalentInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitivePullback
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FieldEvaluation

/-!
# Inheritance under restriction and scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u v
namespace ScaledEmbedding

variable {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y]
    {D : Form Y} {e : X → Y} {r} (h : ScaledEmbedding e r)
include h

lemma inj : Function.Injective e :=
  fun x y he => dist_eq_zero.mp (by rw [h.dist_eq,he,dist_self,mul_zero])

lemma chord_eq [Space X] [Space Y] (x y : X) (t) :
    e (chord x y t) = chord (e x) (e y) t := by
  refine eq_chord ?_ ?_
  · rw [← mul_le_mul_iff_right₀ h.pos, ← h.dist_eq, dist_chord_left, h.dist_eq,
      mul_left_comm]
  · rw [← mul_le_mul_iff_right₀ h.pos, ← h.dist_eq, dist_chord_right, h.dist_eq,
      mul_left_comm]

lemma keeps {a : X → X} {b : Y → Y} (hm : D.MapsTo D b)
    (he : ∀ x, e (a x) = b (e x)) :
    (drawn D e r).MapsTo (drawn D e r) a := by
  intro s f hs hf
  have he' : e ∘ (a ∘ f) = b ∘ (e ∘ f) := funext (fun _ => he _)
  filter_upwards [hm hs (loc_post hf h.lip)] with z hz
  simp only [drawn,he',hz]

variable [WSpace X] [WSpace Y]
    {S T : Type} [TopologicalSpace T] {q : T → S}
    {ρ : deck q →* (X ≃ᵢ X)} {ψ : deck q →* (Y ≃ᵢ Y)}

lemma braid (hw : WMap e) (he : ∀ γ x, e (ρ γ x) = ψ γ (e x))
    (hb : Braid D ψ) : Braid (drawn D e r) ρ where
  space γ := by
    refine ⟨(ρ γ).continuous, fun f g hg => h.inj ?_⟩
    let k : C(Circle,Y) := ⟨_,hw.continuous.comp g.continuous⟩
    rw [he,hw.map g k (fun _ => rfl)]
    exact ((hb.space γ).comp hw).map f k
      (fun z => (he _ _).symm.trans (congrArg _ (hg z)))
  form γ := h.keeps (hb.form γ) (he γ)

variable [Space X] [Space Y] [Scale.{u,v}]

omit [TopologicalSpace T] [Space X] [Space Y] [WSpace X] [WSpace Y] in
lemma shoot_eq {ι : Type} (M : Mesh ι) (g : Cloth ι) (ℓ : ι → ℂ → T) (f : T → X) :
    shoot (drawn D e r) M g ℓ f = r^2 * shoot D M g ℓ (e ∘ f) :=
  h.meshJ _ _ _ _

lemma lit {want} (hw : WMap e)
    (he : ∀ γ x, e (ρ γ x) = ψ γ (e x))
    {ι : Type} {M : Mesh ι} {g : Cloth ι} {ℓ : ι → ℂ → T}
    (hs : Lit want D ψ M g ℓ) :
    Lit want (drawn D e r) ρ M g ℓ := by
  have eqv {f} (hf : Equivariant ρ f) : Equivariant ψ (e ∘ f) :=
    fun γ x => (congrArg _ (hf γ x)).trans (he _ _)
  constructor
  · intro _ _ _ _ hf hLf hk hLk t
    have he := hs.convex (eqv hf) (post_faces hLf h.lip) (eqv hk) (post_faces hLk h.lip) t
    simp only [h.shoot_eq, Function.comp_def,h.chord_eq]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg r)).trans
      (le_of_eq (by simp only [Function.comp_def]; ring))
  · intro ok F L hF hL
    let G x : C(Circle,Y) := ⟨_,hw.continuous.comp (F x).continuous⟩
    have hG (z) : Equivariant ψ (fun x => G x z) := eqv (hF z)
    have hLip : FaceLip (r⁻¹.toNNReal * L) (fun j => G ∘ ℓ j) :=
      CoverCosts.loopLip_iff.mpr fun z => post_faces (CoverCosts.loopLip_iff.mp hL z) h.lip
    obtain ⟨a,b⟩ := hs.mean ok _ hG hLip
    simp only [h.shoot_eq,integral_const_mul]
    refine ⟨a.const_mul _,mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
    have e₀ : e ∘ (fun x => wCenter (F x)) = fun x => wCenter (G x) :=
      funext (fun _ => hw.map _ _ (fun _ => rfl))
    rw [e₀]
    exact b

lemma glow [TopologicalSpace S] (hw : WMap e)
    (he : ∀ γ x, e (ρ γ x) = ψ γ (e x)) (hg : MaxwellEstimates D ψ) :
    MaxwellEstimates (drawn D e r) ρ := by
  intro _ _ M g p ℓ hc hm hp hl
  have hs := hg hc hm hp hl
  exact (h.lit hw he hs.lit).shines

end ScaledEmbedding

theorem DilationBounds.of_prerequisites [CuspComparison.{u}] [Scale.{u,v}] [FieldRecovery.Arch.{u,v}] [Satin.{u}]
    [BoundaryRecovery.{v}] [SurfaceValidity.{u}] : DilationBounds.{u,v} where
  melt hw _ hr hd := by
    intro D hD
    have h : ScaledEmbedding _ _ := ⟨hr,hd⟩
    exact {
      valid := h.valid hw hD
      keeps := fun _ hm he => h.keeps hm he
      pieces := by
        intro _ _ M g _ f _ _
        exact h.meshJ D M g f
      braid := fun he hb => ⟨h.braid hw he hb,h.glow hw he⟩
    }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
