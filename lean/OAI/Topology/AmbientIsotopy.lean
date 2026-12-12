import Mathlib.Topology.Homotopy.Equiv

/-!
An ambient isotopy is a continuous family of homeomorphisms with continuously varying inverses.
A motion supported inside a chart extends by the identity.
-/

namespace OAI.Topology

open Set Function _root_.Topology TopologicalSpace
open scoped unitInterval

noncomputable section

variable {M : Type*} [TopologicalSpace M]

structure AmbientIsotopy (M : Type*) [TopologicalSpace M] where
  homeo (t : I) : M ≃ₜ M
  continuous_apply : Continuous fun z : M × I => homeo z.2 z.1
  continuous_symm_apply : Continuous fun z : M × I => (homeo z.2).symm z.1

namespace AmbientIsotopy

variable (p : AmbientIsotopy M)

def inverse : AmbientIsotopy M where
  homeo t := (p.homeo t).symm
  continuous_apply := p.continuous_symm_apply
  continuous_symm_apply := p.continuous_apply

def const (f : M ≃ₜ M) : AmbientIsotopy M where
  homeo _ := f
  continuous_apply := f.continuous.comp continuous_fst
  continuous_symm_apply := f.symm.continuous.comp continuous_fst

end AmbientIsotopy

end

end OAI.Topology

namespace OAI.Topology.AmbientIsotopy

open Set Function _root_.Topology TopologicalSpace
open scoped unitInterval

noncomputable section

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- Extend a motion supported in the open part of a closed embedding by the identity. -/
theorem extend {f : S → M} (h : IsClosedEmbedding f) {U : Set S} (o : IsOpen (f '' U))
    (p : AmbientIsotopy S) (k : ∀ x, x ∉ U → ∀ t, p.homeo t x = x) :
    ∃ q : AmbientIsotopy M, (∀ t x, q.homeo t (f x) = f (p.homeo t x)) ∧
      ∀ x, x ∉ f '' U → ∀ t, q.homeo t x = x := by
  classical
  let e := h.toIsEmbedding.toHomeomorph
  let P (p : AmbientIsotopy S) (z : M × I) := if t : z.1 ∈ range f then
      f (p.homeo z.2 (e.symm ⟨z.1, t⟩)) else z.1
  have fP (p : AmbientIsotopy S) (t : I) (x) : P p (f x, t) = f (p.homeo t x) := by
    dsimp only [P]; split
    · rw [show (⟨f x, _⟩ : range f) = e x from rfl, Homeomorph.symm_apply_apply]
    · rename_i h; exact False.elim (h (mem_range_self _))
  have nP (p : AmbientIsotopy S) (t : I) (x) (b : x ∉ range f) : P p (x, t) = x := dite_eq_right b
  have uP (p : AmbientIsotopy S) (k : ∀ x, x ∉ U → ∀ t, p.homeo t x = x) (t : I) (x : M)
      (b : x ∉ f '' U) : P p (x, t) = x := by
    by_cases r : x ∈ range f
    · obtain ⟨y, rfl⟩ := r; rw [fP, k y (mt (mem_image_of_mem _) b)]
    exact nP p t x r
  have cP (p : AmbientIsotopy S) (k : ∀ x, x ∉ U → ∀ t, p.homeo t x = x) : Continuous (P p) := by
    let F : Set (M × I) := Prod.fst ⁻¹' range f
    have j : ContinuousOn (P p) F := by
      simp_rw [continuousOn_iff_continuous_domRestrict]
      have a := h.continuous.comp (p.continuous_apply.comp
        ((e.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
          (fun x : F => (show x.val.1 ∈ range f from x.prop)))).prodMk
            (continuous_snd.comp continuous_subtype_val)))
      apply a.congr
      intro x; change _ = P p x.val; dsimp only [P]; rw [dite_eq_left (show x.val.1 ∈ range f from x.prop)]; rfl
    have m : ContinuousOn (P p) (Prod.fst ⁻¹' (f '' U)ᶜ) :=
      continuous_fst.continuousOn.congr (fun x b => uP p k x.2 x.1 b)
    apply continuousOn_univ.mp
    rw [show (univ : Set (M × I)) = F ∪ (Prod.fst ⁻¹' (f '' U)ᶜ) from Eq.symm
      (eq_univ_of_forall (fun x => by
        by_cases h : x.1 ∈ f '' U; exact Or.inl (image_subset_range _ _ h); exact Or.inr h))]
    exact j.union_of_isClosed m (h.isClosed_range.preimage continuous_fst)
      (o.isClosed_compl.preimage continuous_fst)
  have k' : ∀ x, x ∉ U → ∀ t, p.inverse.homeo t x = x :=
    fun x m t => (p.homeo t).symm_apply_eq.mpr (k x m t).symm
  let b : AmbientIsotopy M := {
    homeo := fun t => {
      toFun := fun x => P p (x, t)
      invFun := fun x => P p.inverse (x, t)
      left_inv := fun x => by
        by_cases w : x ∈ range f
        · obtain ⟨y, rfl⟩ := w; dsimp only; rw [fP, fP, inverse, Homeomorph.symm_apply_apply]
        dsimp only; rw [nP _ _ _ w, nP _ _ _ w]
      right_inv := fun x => by
        by_cases w : x ∈ range f
        · obtain ⟨y, rfl⟩ := w; dsimp only; rw [fP, fP, inverse, Homeomorph.apply_symm_apply]
        dsimp only; rw [nP _ _ _ w, nP _ _ _ w]
      continuous_toFun := (cP _ k).comp (Continuous.prodMk_left _)
      continuous_invFun := (cP _ k').comp (Continuous.prodMk_left _) }
    continuous_apply := cP _ k
    continuous_symm_apply := cP _ k' }
  exact ⟨b, fP p, fun x h t => uP p k t x h⟩

end

end OAI.Topology.AmbientIsotopy
