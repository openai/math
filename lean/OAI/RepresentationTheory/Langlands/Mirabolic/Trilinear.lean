module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Cut
public import OAI.RepresentationTheory.Langlands.Mirabolic.Germ

/-!
# Trilinear descent

For trilinear forms with a row test slot and diagonal equivariance
of weight s, the germ gives bilinear forms with mirabolic equivariance
of weight s+1. If the germ vanishes the form factors through test
evaluation at zero.

For representations supporting a column action, cut on the left
vector associates to a bilinear form a trilinear one.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Matrix

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {m : ℕ} {ψ : AddCharacter K}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Descent by germ. -/
def descend [Geometry K] :
    (V →ₗ[ℂ] W →ₗ[ℂ] Distn m K) →ₗ[ℂ] V →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
  LinearMap.llcomp _ _ _ _ (LinearMap.llcomp _ _ _ _ germ)

/-- Make trilinear by cutting the left vector. -/
def tri (π : SmRep (Col m K)) (hψ : ψ ≠ 1) :
    (π →ₗ[ℂ] W →ₗ[ℂ] ℂ) →ₗ[ℂ] π →ₗ[ℂ] W →ₗ[ℂ] Distn m K where
  toFun B :=
    LinearMap.lflip.toLinearMap.comp ((cut π hψ).flip.compr₂ B)
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma tri_apply (π : SmRep (Col m K)) (hψ : ψ ≠ 1) (B : π →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (v : π) (w : W) (φ : tests m K) :
    tri π hψ B v w φ = B (cut π hψ φ v) w := rfl

lemma tri_injective (π : SmRep (Col m K)) (hψ : ψ ≠ 1) :
    Function.Injective (tri (W := W) π hψ) := by
  intro B B' h
  ext v w
  obtain ⟨φ,e⟩ := cut_identity π hψ v
  rw [← e, ← tri_apply, ← tri_apply, h]

variable [Geometry K]
open Geometry

lemma descend_apply (T : V →ₗ[ℂ] W →ₗ[ℂ] Distn m K) (v : V) (w : W) :
    descend T v w = germ (T v w) := rfl

lemma germ_mul {D E : Distn m K} {f : Row m K → ℂ} (hf : IsLocallyConstant f)
    (h : ∀ φ, D φ = E (testMul f hf φ)) :
    germ D = f (eLast m K) * germ E := by
  rw [← smul_eq_mul, ← map_smul]
  refine germ_eq (hf.eventually_eq (eLast m K)) fun φ hφ => ?_
  rw [h, LinearMap.smul_apply, ← map_smul]
  congr 1
  apply Subtype.ext
  funext x
  change f x * φ.val x = f _ * φ.val x
  by_cases hx : φ.val x = 0
  · rw [hx,mul_zero,mul_zero]
  rw [show f x = _ from hφ hx]

omit [LocalFld K] [IsUltrametricDist K] [Geometry K] in
lemma support_move {g : MGL m K} {s : Set (Row m K)} {φ : tests m K}
    (hφ : Function.support φ.val ⊆ (actHomeo g⁻¹) ⁻¹' s) :
    Function.support (move g φ).val ⊆ s := by
  intro x hx
  have : act (act x g) g⁻¹ ∈ s := hφ hx
  simpa [act_act] using this

def TriEquivariant (π τ : SmRep (MGL m K)) (s : ℂ)
    (T : π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K) : Prop :=
  ∀ g v w φ, T (π.ρ g v) (τ.ρ g w) (move g φ) = nu s g * T v w φ

namespace TriEquivariant

variable {π τ : SmRep (MGL m K)} {s : ℂ} {T : π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K}
    (h : TriEquivariant π τ s T)
include h

lemma local_density (v : π) (w : τ) :
    ∃ s ∈ 𝓝 (eLast m K), ∀ φ : tests m K, Function.support φ.val ⊆ s →
      T v w φ = descend T v w * vol φ := by
  rw [descend_apply]
  apply density
  filter_upwards [π.smooth v, τ.smooth w, eventually_nu s] with g hv hw hn φ
  simpa only [hv,hw,hn,one_mul] using h g v w φ

lemma equiv {g : MGL m K} (hg : g ∈ mirab m K) (v : π) (w : τ) :
    descend T (π.ρ g v) (τ.ρ g w) = nu (s+1) g * descend T v w := by
  obtain ⟨u,hu,e⟩ := h.local_density v w
  have ht : Tendsto (actHomeo (g⁻¹)⁻¹) (𝓝 (eLast m K)) (𝓝 (eLast m K)) := by
    rw [inv_inv]
    have t := (actHomeo g).continuous.tendsto (eLast m K)
    rwa [show actHomeo g (eLast m K) = _ from mem_mirab.mp hg] at t
  rw [descend_apply]
  refine germ_density (ht hu) fun φ hφ => ?_
  have he := h g v w (move g⁻¹ φ)
  rw [← move_mul, mul_inv_cancel, move_one, e _ (support_move hφ), vol_move] at he
  have hn : nu (-1) g⁻¹ = nu 1 g := by
    rw [nu_neg, nu, map_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv]
  rw [he,hn,nu_add]
  ring

lemma zero_of_zero (hz : descend T = 0) (v : π) (w : τ)
    {φ : tests m K} (hφ : φ.val 0 = 0) : T v w φ = 0 := by
  refine dist_glue _ _ fun x hx => ?_
  obtain ⟨g,rfl⟩ := hit x (by rintro rfl; exact hx hφ)
  obtain ⟨u,hu,e⟩ := h.local_density (π.ρ g v) (τ.ρ g w)
  have ht := (actHomeo g⁻¹).continuous.tendsto (lastRow g)
  have hi : (actHomeo g⁻¹) (lastRow g) = eLast m K := by
    change act (act _ g) g⁻¹ = _
    simp [act_act]
  rw [hi] at ht
  refine ⟨_, ht hu, fun η hη => ?_⟩
  apply (mul_eq_zero.mp _).resolve_left (nu_ne s g)
  rw [← h, e _ (support_move hη), hz]
  simp

end TriEquivariant

/-- The property of a specialization of a trilinear form at a row r. -/
def AtRow (r : Row m K) (T : V →ₗ[ℂ] W →ₗ[ℂ] Distn m K)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) : Prop :=
  ∀ {v v' w w'} {f : Row m K → ℂ} (hf : IsLocallyConstant f),
    (∀ φ, T v w φ = T v' w' (testMul f hf φ)) → B v w = f r * B v' w'

lemma descend_at (T : V →ₗ[ℂ] W →ₗ[ℂ] Distn m K) :
    AtRow (eLast m K) T (descend T) :=
  fun hf h => germ_mul hf h

omit [LocalFld K] [IsUltrametricDist K] [Geometry K] in
lemma AtRow.const {r : Row m K} {T : V →ₗ[ℂ] W →ₗ[ℂ] Distn m K}
    {B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (h : AtRow r T B)
    {v v' w w'} {c : ℂ} (e : ∀ φ, T v w φ = c * T v' w' φ) : B v w = c * B v' w' :=
  h (f := fun _ => c) (by rw [IsLocallyConstant.iff_eventually_eq]; simp) fun φ => (e φ).trans (map_smul _ c φ).symm

lemma TriEquivariant.terminal {π τ : SmRep (MGL m K)} {s : ℂ}
    {T : π →ₗ[ℂ] τ →ₗ[ℂ] Distn m K}
    (h : TriEquivariant π τ s T) (hz : descend T = 0) (hne : T ≠ 0) :
    ∃ B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ, B ≠ 0 ∧ AtRow 0 T B ∧
      ∀ g v w, B (π.ρ g v) (τ.ρ g w) = nu s g * B v w := by
  obtain ⟨u,hc,ho,hu,_⟩ := get_clopen (univ_mem (f := 𝓝 (0 : Row m K)))
  let φ := testUnit hc ho.isOpen
  have hφ : φ.val 0 = 1 := indicator_of_mem hu _
  let B := T.compr₂ (LinearMap.flip LinearMap.id φ)
  have eval v w (f : tests m K) : T v w f = f.val 0 * B v w := by
    have he : (f - f.val 0 • φ).val 0 = 0 := by
      change f.val 0 - f.val 0 * φ.val 0 = 0
      rw [hφ,mul_one,sub_self]
    have hh := h.zero_of_zero hz v w he
    rw [map_sub, map_smul] at hh
    exact sub_eq_zero.mp hh
  refine ⟨B, ?_, ?_, ?_⟩
  · intro e
    apply hne
    ext v w f
    simp [eval,e]
  · intro v v' w w' f hf e
    change T v w φ = _
    rw [e, eval, testMul_apply, hφ, mul_one]
  · intro g v w
    have he := h g v w φ
    rw [eval, move_apply, act, Matrix.zero_vecMul, hφ, one_mul] at he
    exact he

end OAI.RepresentationTheory.Langlands.Mirabolic
