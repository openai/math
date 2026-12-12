module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Triangle

/-!
# Local prices at archimedean embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

variable [Nonempty X] [Nonempty Y]

section

variable [Fintype X] [Fintype Y]

lemma safe (L : Layout Plane X) (N : Layout Plane Y)
    {M : Matrix X Y K} {b} (h : Op (M.map σ) b) (y) :
    P.ρ L (M *ᵥ y) ≤ cold v (L.prod N) (vec M) * b ^ t * P.ρ N y :=
  P.pay (.sure M le_rfl h rfl)

lemma pure {M : Matrix X Y K} {b} (hp : (LX.prod LY).Pure (vec M))
    (h : Op (M.map σ) b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y :=
  P.pay (.free M hp h rfl)

lemma pure_one {M : Matrix X Y K} (hp : (LX.prod LY).Pure (vec M))
    (h : Op (M.map σ) 1) (y) : P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by simpa using P.pure hp h y

end

variable [Finite X] [Finite Y]

lemma pull {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← policy_apply]
  exact P.pure_one (policy_pure hl) (by rw [policy_map]; exact Op.policy hf) y

lemma embed {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f)
    (y : Y → K) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  refine le_antisymm (P.pull hl hf _) ?_
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_one (policy_transpose_pure hl)
    (by rw [Matrix.transpose_map,policy_map]; exact (Op.policy hf).transpose) _

lemma mask {f : X → K} (hf : LX.Pure f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ‖σ (f i)‖ ≤ b) (x) :
    P.ρ LX (fun i => f i * x i) ≤ b ^ t * P.ρ LX x := by
  let := Fintype.ofFinite X
  rw [show (fun i => f i * x i) = Matrix.diagonal f *ᵥ x by
    funext i; simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]]
  refine P.pure ?_ ?_ _
  · refine ((hf.pull (LX.local_fst LX)).mul (policy_pure (K := K) LX.local_id)).congr ?_
    intro i
    simp [vec,Matrix.diagonal_apply,policy]
  · rw [show (Matrix.diagonal f).map σ = Matrix.diagonal (σ ∘ f) by
      ext; simp [Matrix.diagonal_apply,apply_ite σ]]
    exact Op.diagonal _ hb h

lemma smul_le (L : Layout Plane X) (a : K) (x) :
    P.ρ L (a • x) ≤ ‖σ a‖ ^ t * P.ρ L x :=
  P.mask (L.pure_const a) (norm_nonneg _) (fun _ => le_rfl) x

lemma smul (L : Layout Plane X) (a : K) (x) :
    P.ρ L (a • x) = ‖σ a‖ ^ t * P.ρ L x := by
  by_cases ha : a = 0
  · simp [ha,Real.zero_rpow P.tpos.ne']
  have h := P.smul_le L a⁻¹ (a • x)
  rw [inv_smul_smul₀ ha,map_inv₀,norm_inv,Real.inv_rpow (norm_nonneg _)] at h
  have : 0 < ‖σ a‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha)
  exact le_antisymm (P.smul_le ..) ((le_inv_mul_iff₀ (by positivity)).mp h)

lemma lower (L : Layout Plane X) (x) (i : X) : ‖σ (x i)‖ ^ t ≤ P.ρ L x := by
  have h := P.pull (ground.local_const L i) (fun _ _ _ => Subsingleton.elim ..) x
  rwa [show x ∘ (fun _ : Unit => i) = x i • 1 from funext fun _ => (mul_one _).symm,
    smul, P.unit, mul_one] at h

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
