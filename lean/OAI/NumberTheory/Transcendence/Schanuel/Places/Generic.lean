module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.OrbitHull
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric
import OAI.NumberTheory.Transcendence.Tensor.Flat.Compact

/-!
# Galois invariance of the limiting profile

Taking an ultralimit over automorphisms fixing the algebraic numbers gives a profile whose value
agrees with the supremum over each orbit.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

def turn (v : Profile) (σ : Arch) : Profile where
  ρ L x := v.ρ L (σ ∘ x)
  nonneg _ _ := v.nonneg ..
  zero {X} _ _ L := by
    rw [show σ ∘ (0 : X → ℂ) = 0 from funext fun _ => map_zero σ]
    exact v.zero _
  mono h := v.mono (h.hom σ)
  prod L x := by
    rw [← v.prod]
    congr 1
    ext
    simp
  weak s := by
    obtain ⟨c,hc,h⟩ := v.weak s
    refine ⟨c,hc,fun L hL _ _ _ x => ?_⟩
    rw [show σ ∘ ∑ i, x i = ∑ i, σ ∘ x i by ext; simp]
    exact h L hL _

lemma turn_cold {v : Profile} (h : TightConic v) (σ : Arch) : TightConic (turn v σ) := by
  constructor
  · intro a b
    have e (I : Type) : σ ∘ shared I Bool ℂ = shared I Bool ℂ := by
      ext
      simp [shared,apply_ite σ]
    simpa [Profile.overhead,Profile.shPrice,Profile.log,turn,e] using h.tight a b
  · intro S X _ _ L x p q a b ha hb
    exact h.conic L (σ ∘ x) p q ha hb

public lemma map_pow_tensor (σ : Arch) (x : X → ℂ) (n : ℕ) :
    σ ∘ tpow x n = tpow (σ ∘ x) n := by
  ext
  simp

variable {w v : Profile}

public lemma span_loss [Finite X] [Nonempty X] (h : v.Good) (L : Layout Plane X)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → X) → ℂ)),
      (∀ x ∈ A, IsSymmetric x) →
      (∀ x ∈ A, v.ρ (L.pow n) x ≤ a ^ n) →
      ∀ x ∈ Submodule.span ℂ A, v.ρ (L.pow n) x ≤ b ^ n := by
  have t : (1:ℝ) < 2 := by norm_num
  filter_upwards [Profile.eventually_span L
    (sub_pos.mpr (Real.logb_lt_logb t ha hab))] with n hn
  have e {r : ℝ} (hr : 0 < r) : (2:ℝ) ^ (Real.logb 2 r * n) = r ^ n := by
    rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) t.ne' hr]
  simpa only [add_sub_cancel, e ha, e (ha.trans hab)] using hn v h (Real.logb 2 a)

public structure Generic (w v : Profile) : Prop extends TightConic v where
  limit : ∃ u : Ultrafilter Auto, ∀ {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → ℂ),
    Tendsto (fun g : Auto => w.ρ L (g.val ∘ x)) u (𝓝 (v.ρ L x))
  pay {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ)
      {a : ℝ} (ha : v.ρ L x < a) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ hull (tpow x n), w.ρ (L.pow n) y ≤ a ^ n

public theorem generic (h : TightConic w) : ∃ v, Generic w v := by
  obtain ⟨u,hu⟩ := rich
  obtain ⟨v,hv,hl⟩ := TightConic.compact u (fun g => turn_cold h g.val)
  refine ⟨v,hv,⟨u,hl⟩,?_⟩
  intro X _ _ L x b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨n,pos,hn⟩ := ((eventually_gt_atTop 0).and
    (span_loss h.tight.good L ((v.nonneg L x).trans_lt ha) hab)).exists
  refine ⟨n,pos,?_⟩
  let A := {y | IsSymmetric y ∧ w.ρ (L.pow n) y ≤ a ^ n}
  suffices hull (tpow x n) ≤ Submodule.span ℂ A from
    fun y hy => hn A (fun _ => And.left) (fun _ => And.right) y (this hy)
  apply hu
  filter_upwards [(hl L x).eventually (gt_mem_nhds ha)] with g hg
  rw [map_pow_tensor]
  exact ⟨isSymmetric_tpow _ _, by rw [w.pow]; exact pow_le_pow_left₀ (w.nonneg ..) hg.le _⟩

namespace Generic

variable [Finite X] [Nonempty X] (h : Generic w v)
include h

lemma bounds (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    w.ρ L (g ∘ x) ≤ v.ρ L x := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n,hn,p⟩ := h.pay L x ha
  refine le_of_pow_le_pow_left₀ hn.ne' ((v.nonneg L x).trans ha.le) ?_
  rw [← w.pow, ← map_pow_tensor]
  exact p _ (Submodule.subset_span ⟨⟨g,hg⟩, rfl⟩)

lemma invariant_le (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    v.ρ L (g ∘ x) ≤ v.ρ L x := by
  obtain ⟨u,hu⟩ := h.limit
  refine le_of_tendsto (hu _ _) (.of_forall fun f => ?_)
  exact h.bounds L x (g := f.val * g) (fun z hz => by
    rw [AlgEquiv.mul_apply, hg z hz, f.property z hz])

public theorem invariant (L : Layout Plane X) (x : X → ℂ) {g : Arch} (hg : Fix g) :
    v.ρ L (g ∘ x) = v.ρ L x := by
  refine le_antisymm (h.invariant_le L x hg) ?_
  have f : Fix g.symm := fun z hz => g.injective (by simp [hg z hz])
  simpa [Function.comp_def] using h.invariant_le L (g ∘ x) f

public theorem agree (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ alpha) :
    v.ρ L x = w.ρ L x := by
  obtain ⟨u,hu⟩ := h.limit
  refine tendsto_nhds_unique_of_eventuallyEq (hu L x) tendsto_const_nhds ?_
  exact .of_forall (fun g => congrArg _ (funext fun i => g.property _ (hx i)))

end Generic

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
