module
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates among evaluations

A finite-dimensional space is coordinatized by a subset of any separating family of tests.
We use this both to rigidify sections on projective fibers and for an elementary regularity
argument in the proof of seesaw.
-/

public section
open Module

namespace SAV.PV

variable {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Extend independent tests in `s₀` to a coordinate system. -/
theorem coordinates_of_separating (ℓ : ι → Dual k W)
    (hsep : ∀ w, (∀ i, ℓ i w = 0) → w = 0)
    {s₀ : Set ι} (h : LinearIndepOn k ℓ s₀) :
    ∃ s : Set ι, s.Finite ∧ s₀ ⊆ s ∧
      ∃ b : Basis s k W, ∀ w i, b.repr w i = ℓ i.val w := by
  classical
  obtain ⟨s, -, hs, hspan, hli⟩ := exists_linearIndepOn_extension h (Set.subset_univ _)
  let D := Submodule.span k (ℓ '' s)
  have hbot : D.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro w hw
    exact hsep w fun i => (Submodule.mem_dualCoannihilator w).mp hw _ (hspan ⟨i, trivial, rfl⟩)
  have htop : ⊤ ≤ Submodule.span k (Set.range fun i : s => ℓ i) := by
    rw [← Set.image_eq_range]
    change ⊤ ≤ D
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), hbot,
        Submodule.dualAnnihilator_bot]
  let d : Basis s k (Dual k W) := .mk hli htop
  have hd (i) : d i = ℓ i.val := Basis.mk_apply ..
  haveI : Finite s := LinearIndependent.finite hli
  refine ⟨s, Set.finite_coe_iff.mp inferInstance, hs, d.dualBasis.map (evalEquiv k W).symm, ?_⟩
  intro w i
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hd]
  rfl
variable {X : Type*}

/-- Evaluation on `a` has trivial kernel. -/
@[expose] def Detects (a : Set X) (F : Submodule k (X → k)) : Prop :=
  ∀ f ∈ F, (∀ x ∈ a, f x = 0) → f = 0

/-- Evaluation on `a` is surjective. -/
@[expose] def Interpolates (a : Set X) (F : Submodule k (X → k)) : Prop :=
  ∀ v : a → k, ∃ f ∈ F, ∀ x : a, f x = v x

lemma Interpolates.mono {a : Set X} {F G : Submodule k (X → k)}
    (h : Interpolates a F) (hm : F ≤ G) : Interpolates a G := by
  intro v
  obtain ⟨f, hf, he⟩ := h v
  exact ⟨f, hm hf, he⟩

lemma Detects.le {a : Set X} {F G : Submodule k (X → k)}
    (hF : Detects a F) (hG : Interpolates a G) (h : G ≤ F) :
    F ≤ G := by
  intro f hf
  obtain ⟨g, hg, he⟩ := hG (fun x => f x)
  have hall (x) (hx : x ∈ a) : (g - f) x = 0 := sub_eq_zero.mpr (he ⟨x, hx⟩)
  rw [← sub_eq_zero.mp (hF _ (F.sub_mem (h hg) hf) hall)]
  exact hg

/-- Choose test points, including one prescribed non-base point. -/
lemma exists_tests (F : Submodule k (X → k)) [FiniteDimensional k F]
    (x₀ : X) (h : ∃ f ∈ F, f x₀ ≠ 0) :
    ∃ a : Set X, a.Finite ∧ x₀ ∈ a ∧ Detects a F ∧ Interpolates a F := by
  classical
  let ℓ : X → Dual k F := fun x => (LinearMap.proj x).comp F.subtype
  have hs (w : F) (hw : ∀ x, ℓ x w = 0) : w = 0 :=
    Subtype.ext (funext hw)
  have hli : LinearIndepOn k ℓ {x₀} := by
    rw [linearIndepOn_singleton_iff]
    intro he
    obtain ⟨f, hf, hn⟩ := h
    exact hn (DFunLike.congr_fun he ⟨f, hf⟩)
  obtain ⟨a, ha, hx, b, hb⟩ := coordinates_of_separating ℓ hs hli
  letI := ha.fintype
  have hv (f : F) (x : a) : b.equivFun f x = f.val x.val := hb f x
  refine ⟨a, ha, hx rfl, ?_, ?_⟩
  · intro f hf he
    have : (⟨f, hf⟩ : F) = 0 := b.equivFun.injective (by
      rw [map_zero]
      exact funext fun x => (hv _ x).trans (he x x.prop))
    exact congrArg Subtype.val this
  · intro v
    obtain ⟨f, rfl⟩ := b.equivFun.surjective v
    exact ⟨_, f.prop, fun x => (hv f x).symm⟩

lemma Interpolates.transport {a : Set X} {F G : Submodule k (X → k)}
    {u : X → k} (h : Interpolates a F) (hu : ∀ x, u x ≠ 0)
    (hm : ∀ f ∈ F, f * u ∈ G) : Interpolates a G := by
  intro v
  obtain ⟨f, hf, he⟩ := h (fun x => v x / u x)
  exact ⟨_, hm f hf, fun x => (eq_div_iff (hu x)).mp (he x)⟩

lemma Detects.transport {a : Set X} {F G : Submodule k (X → k)}
    {u : X → k} (h : Detects a F) (hu : ∀ x, u x ≠ 0)
    (hm : ∀ f ∈ G, f / u ∈ F) : Detects a G := by
  intro f hf he
  have hz := h _ (hm f hf) (fun x hx => by rw [Pi.div_apply, he x hx, zero_div])
  exact funext fun x => (div_eq_zero_iff.mp (congrFun hz x)).resolve_right (hu x)

end SAV.PV
