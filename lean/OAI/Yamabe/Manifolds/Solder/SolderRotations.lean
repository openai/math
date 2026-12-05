module

public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Riemannian.Families
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Manifolds.Solder.Orientation
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
Comparison of solder fields by rotations. Two invertible solder
fields inducing the same oriented metric differ by a unique rotation.
Moreover, regularly varying solder fields (with respect to two
bundles) give a regular bundle isomorphism, without needing further
assumptions on the bundles. This characterization also works if one
or both bundles are trivial.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Solder

open Set Filter Topology
open Fredholm Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : Bundle X SO4} {n : ℕ∞} {s : Set X} {x : X}

/-- The rotation comparing two solder fields (when unique). -/
@[irreducible]
def compare (θ σ : Solder X E4) (x : X) : SO4 :=
  Classical.epsilon fun k ↦ SO4.mat k ∘L θ x = σ x

private lemma exists_mat {A : E4 →L[ℝ] E4} (ha : IsGramIso (Gram.std E4) (Gram.std E4) A)
    (hp : LinearOrientation.Pos (LinearOrientation.coordinateOrientation 4) (LinearOrientation.coordinateOrientation 4) A) : ∃ k : SO4, SO4.mat k = A := by
  have hn (x) : ‖A x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact ha.map x x
  let e : E4 ≃ₗᵢ[ℝ] E4 :=
    { LinearEquiv.ofBijective A.toLinearMap hp.bijective with norm_map' := hn }
  exact ⟨SO4.mk e (LinearOrientation.pos_iff_det_pos.mp hp), rfl⟩

lemma rotate_compare (θ σ : Solder X E4)
    (hθ : (θ x).IsInvertible) (hσ : (σ x).IsInvertible)
    (hm : θ.metric x = σ.metric x) (ho : θ.orient x = σ.orient x) :
    θ.rotate (θ.compare σ) x = σ x := by
  let A := σ x ∘L (θ x).inverse
  have he : A ∘L θ x = σ x := ContinuousLinearMap.ext fun v ↦ by
    simp only [A, ContinuousLinearMap.comp_apply, hθ.inverse_apply_self]
  have hu : IsGramIso (θ.metric x) (Gram.std E4) (θ x) := .of_pull _ hθ
  have hv : IsGramIso (θ.metric x) (Gram.std E4) (σ x) := hm.symm ▸ IsGramIso.of_pull _ hσ
  have hp : LinearOrientation.Pos (θ.orient x) (LinearOrientation.coordinateOrientation 4) (A ∘L θ x) := by
    rw [he, ho]
    exact σ.pos_orient hσ
  obtain ⟨k, hk⟩ := exists_mat (hv.comp hu.inverse) (hp.of_comp_right (θ.pos_orient hθ))
  have h : ∃ k, SO4.mat k ∘L θ x = σ x := ⟨k, by rw [hk]; exact he⟩
  change SO4.mat (θ.compare σ x) ∘L θ x = σ x
  unfold compare
  exact Classical.epsilon_spec h

lemma eq_of_rotate_eq (θ : Solder X E4) (hθ : (θ x).IsInvertible)
    {k l : X → SO4} (he : θ.rotate k x = θ.rotate l x) : k x = l x := by
  apply SO4.mat_injective
  refine ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hθ.surjective w
  exact DFunLike.congr_fun he v

local notation "ρ" => OrthogonalAction.rot SO4 E4

omit [Model X E] in
lemma smoothBundleMapWithin_iff_smoothSectionWithin_mat (P Q : Bundle X SO4) {k : X → SO4} :
    P.SmoothBundleMapWithin Q n k s x ↔ ((P.push ρ).hom (Q.push ρ)).SmoothSectionWithin n (fun y ↦ SO4.mat (k y)) s x := by
  rw [Bundle.SmoothBundleMapWithin, SO4.sw_iff]
  rfl

omit [Model X E] in
private lemma smoothBundleMapWithin_aux {R : VectorBundle X E} {θ σ : X → E →L[ℝ] E4}
    (hθ : (R.hom (P.push ρ)).SmoothSectionWithin n θ s x)
    (hσ : (R.hom (Q.push ρ)).SmoothSectionWithin n σ s x)
    (hi : ∀ᶠ y in 𝓝[insert x s] x, (θ y).IsInvertible)
    {k : X → SO4} (he : ∀ᶠ y in 𝓝[insert x s] x, SO4.mat (k y) ∘L θ y = σ y) :
    P.SmoothBundleMapWithin Q n k s x := by
  rw [smoothBundleMapWithin_iff_smoothSectionWithin_mat]
  have hx := hi.self_of_nhdsWithin (mem_insert ..)
  have := FiniteDimensional.of_injective (θ x).toLinearMap hx.injective
  refine (hσ.clm_comp (hθ.clm_inverse hx)).congr_of_eventuallyEq_insert ?_
  filter_upwards [hi, he] with y hi he
  rw [← he]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hi.self_apply_inverse]

section
variable {θ σ : Solder X E4}

lemma RegularWithin.smoothBundleMapWithin_of_rotate_eq (hθ : P.SmoothSolderWithin n θ s x)
    (hσ : Q.SmoothSolderWithin n σ s x)
    {k : X → SO4} (he : ∀ᶠ y in 𝓝[insert x s] x, θ.rotate k y = σ y) :
    P.SmoothBundleMapWithin Q n k s x :=
  smoothBundleMapWithin_aux hθ.1 hσ.1 hθ.2 he

lemma RegularWithin.smoothBundleMapWithin_compare (hθ : P.SmoothSolderWithin n θ s x)
    (hσ : Q.SmoothSolderWithin n σ s x)
    (hm : θ.metric =ᶠ[𝓝[insert x s] x] σ.metric)
    (ho : θ.orient =ᶠ[𝓝[insert x s] x] σ.orient) :
    P.SmoothBundleMapWithin Q n (θ.compare σ) s x := by
  refine hθ.smoothBundleMapWithin_of_rotate_eq hσ ?_
  filter_upwards [hθ.2, hσ.2, hm, ho] with y hy hy' he he'
    using θ.rotate_compare σ hy hy' he he'

lemma RegularAt.smoothBundleMapAt_compare (hθ : P.SmoothSolderAt n θ x) (hσ : Q.SmoothSolderAt n σ x)
    (hm : θ.metric =ᶠ[𝓝 x] σ.metric) (ho : θ.orient =ᶠ[𝓝 x] σ.orient) :
    P.SmoothBundleMapAt Q n (θ.compare σ) x :=
  hθ.smoothBundleMapWithin_compare hσ (hm.filter_mono nhdsWithin_le_nhds) (ho.filter_mono nhdsWithin_le_nhds)

lemma RegularOn.smoothBundleMapOn_compare (hθ : P.SmoothSolderOn n θ s) (hσ : Q.SmoothSolderOn n σ s)
    (hm : EqOn θ.metric σ.metric s) (ho : EqOn θ.orient σ.orient s) :
    P.SmoothBundleMapOn Q n (θ.compare σ) s := by
  intro x hx
  refine (hθ x hx).smoothBundleMapWithin_compare (hσ x hx) ?_ ?_ <;> rw [insert_eq_of_mem hx]
  · exact eventually_mem_nhdsWithin.mono hm
  · exact eventually_mem_nhdsWithin.mono ho

lemma RegularOn.exists_rotate_eq (hθ : P.SmoothSolderOn n θ s) (hσ : Q.SmoothSolderOn n σ s)
    (hm : EqOn θ.metric σ.metric s) (ho : EqOn θ.orient σ.orient s) :
    ∃ k, P.SmoothBundleMapOn Q n k s ∧ EqOn (θ.rotate k) σ s :=
  ⟨_, hθ.smoothBundleMapOn_compare hσ hm ho, fun x hx ↦ θ.rotate_compare σ
    ((hθ x hx).2.self_of_nhdsWithin (mem_insert ..))
    ((hσ x hx).2.self_of_nhdsWithin (mem_insert ..))
    (hm hx) (ho hx)⟩

lemma RegularOn.exists_rotate_eq_one (hθ : θ.RegularOn 1 n s) (hσ : σ.RegularOn 1 n s)
    (hm : EqOn θ.metric σ.metric s) (ho : EqOn θ.orient σ.orient s) :
    ∃ k : X → SO4, SmoothOn n k s ∧ EqOn (θ.rotate k) σ s := by
  obtain ⟨k, hk, he⟩ := hθ.exists_rotate_eq (P := 1) (Q := 1) hσ hm ho
  exact ⟨k, by simpa [Bundle.SmoothBundleMapOn, Bundle.SmoothBundleMapWithin, SmoothOn] using hk, he⟩

end

section

variable {T : Type*} [TopologicalSpace T] [Space T]
  {θ σ : T → Solder X E4} {t : T}

lemma RegularFamilyWithin.smoothBundleMapWithin_of_rotate_eq
    (hθ : P.SolderFamilyWithin n θ s t x) (hσ : Q.SolderFamilyWithin n σ s t x)
    {k : T × X → SO4} (he : ∀ᶠ z in 𝓝[insert (t, x) (Prod.snd ⁻¹' s)] (t, x),
      (θ z.1).rotate (fun y ↦ k (z.1, y)) z.2 = σ z.1 z.2) :
    (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) n k (Prod.snd ⁻¹' s) (t, x) := by
  refine smoothBundleMapWithin_aux (R := (tangentBundle X).pull Prod.snd)
    (θ := fun z ↦ θ z.1 z.2) (σ := fun z ↦ σ z.1 z.2) ?_ ?_ hθ.2 he
  · rw [← Bundle.pull_push, Bundle.hom_pull]
    exact hθ.1
  · rw [← Bundle.pull_push, Bundle.hom_pull]
    exact hσ.1

lemma RegularFamilyWithin.smoothBundleMapWithin_compare (hθ : P.SolderFamilyWithin n θ s t x)
    (hσ : Q.SolderFamilyWithin n σ s t x)
    (hm : ∀ᶠ z in 𝓝[insert (t, x) (Prod.snd ⁻¹' s)] (t, x),
      (θ z.1).metric z.2 = (σ z.1).metric z.2)
    (ho : ∀ᶠ z in 𝓝[insert (t, x) (Prod.snd ⁻¹' s)] (t, x),
      (θ z.1).orient z.2 = (σ z.1).orient z.2) :
    (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) n (fun z ↦ (θ z.1).compare (σ z.1) z.2)
      (Prod.snd ⁻¹' s) (t, x) := by
  refine hθ.smoothBundleMapWithin_of_rotate_eq hσ ?_
  filter_upwards [hθ.2, hσ.2, hm, ho] with z h h' he he'
    using rotate_compare _ _ h h' he he'

lemma RegularFamilyAt.smoothBundleMapAt_compare (hθ : P.SolderFamilyAt n θ t x)
    (hσ : Q.SolderFamilyAt n σ t x)
    (hm : ∀ᶠ z in 𝓝 (t, x), (θ z.1).metric z.2 = (σ z.1).metric z.2)
    (ho : ∀ᶠ z in 𝓝 (t, x), (θ z.1).orient z.2 = (σ z.1).orient z.2) :
    (P.pull Prod.snd).SmoothBundleMapAt (Q.pull Prod.snd) n (fun z ↦ (θ z.1).compare (σ z.1) z.2) (t, x) :=
  hθ.smoothBundleMapWithin_compare hσ (hm.filter_mono nhdsWithin_le_nhds) (ho.filter_mono nhdsWithin_le_nhds)

lemma RegularFamilyAt.smoothFrameAt_compare (hθ : RegularFamilyAt 1 n θ t x)
    (hσ : Q.SolderFamilyAt n σ t x)
    (hm : ∀ᶠ z in 𝓝 (t, x), (θ z.1).metric z.2 = (σ z.1).metric z.2)
    (ho : ∀ᶠ z in 𝓝 (t, x), (θ z.1).orient z.2 = (σ z.1).orient z.2) :
    (Q.pull Prod.snd).SmoothFrameAt n (fun z ↦ (θ z.1).compare (σ z.1) z.2) (t, x) := by
  simpa [Bundle.SmoothBundleMapAt, Bundle.SmoothBundleMapWithin, Bundle.SmoothFrameAt, Bundle.SmoothFrameWithin] using hθ.smoothBundleMapAt_compare (P := 1) hσ hm ho

end

end Yamabe.Manifolds.Solder

end

end

end OAI
