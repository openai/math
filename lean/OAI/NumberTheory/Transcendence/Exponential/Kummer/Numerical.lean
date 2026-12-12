module

public import OAI.NumberTheory.Transcendence.Exponential.Kummer.Spec
public import OAI.NumberTheory.Transcendence.Exponential.LogScaled
public import OAI.NumberTheory.Transcendence.Exponential.BasicExclusion
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Independence
import OAI.NumberTheory.Transcendence.Shared.LogSpan
import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.Fields.Linear

/-! From Kummer character obstruction to numerical independence. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Kummer Groups Arith IntermediateField Matrix Complex Set

section Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Option ι → ℂ}

private def entries (i : ι) (g : GL (Rows ι) ℂ) (j : Option ι) : ℂ :=
  j.elim (g.val ⟨i, 0⟩ ⟨i, 0⟩) (fun k => g.val ⟨k, 0⟩ ⟨k, 1⟩)

private theorem entries_point (i : ι) (a : ℂˣ) (b : ι → ℂ) (j : Option ι) :
    entries i (point a b) j = j.elim a.val b := by
  simp [entries]

private theorem entries_image (i : ι) :
    zClosure (entries i '' (group ι : Set (GL (Rows ι) ℂ))) = univ := by
  have h : ∀ _ : Option ι, Set.Infinite ({0}ᶜ : Set ℂ) := fun _ => (finite_singleton _).infinite_compl
  refine eq_univ_of_univ_subset ?_
  rw [← zClosure_pi_grid h]
  apply zClosure_mono
  intro y hy
  refine ⟨point (Units.mk0 (y none) (hy none)) (y ∘ some), point_mem .., funext fun j => ?_⟩
  rw [entries_point]
  cases j <;> rfl

variable [Nonempty ι]

/-- Genericity on this group means independence of the parameters.
Excluded mixed Tate–exponential binomials then give independence with exp β. -/
private theorem finite_core (h : Obstruction)
    (ht : x none = tatePeriod) (hm : ∀ i, x i ∈ logSpace)
    (hi : LinearIndependent ℚ x) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) ∧
    (BasicExclusion → ∀ β : qbar, β ≠ 0 →
      Transcendental ↥(σ.S.adjoinSet (range (σ.ι ∘ x))) (σ.ι (exp β))) := by
  let i : ι := Classical.ofNonempty
  have hl : (fun k : Option ι => k.elim tatePeriod (x ∘ some)) = x :=
    funext (by rintro (_ | _); exact ht.symm; rfl)
  have ho := h ι (x ∘ some) (fun k => hm _) (hl.symm ▸ hi) σ σ.S le_rfl
  let g := point tatePeriodUnit (x ∘ some)
  have he : entries i g = x := (funext (entries_point i tatePeriodUnit (x ∘ some))).trans hl
  constructor
  · have he' : entries i (GeneralLinearGroup.map σ.ι.toRingHom g) = σ.ι ∘ x := by
      rw [← he]
      exact funext (by rintro (_ | _) <;> rfl)
    have hr : Regular (entries i) := regular_pi (by
      rintro (_ | k)
      all_goals simp only [entries, Option.elim_none, Option.elim_some]; fun_prop)
    have heq : EquivariantOver σ.S (entries i) := by
      intro τ _ g'
      exact funext (by rintro (_ | _) <;> rfl)

    rw [ai_iff_zClosureOver, ← he']
    exact (hr.zClosureOver_eq_image heq ho.generic).trans (entries_image i)
  · intro hexc β hβ halg
    have hmle : σ.S.adjoinSet (range (σ.ι ∘ x)) ≤ σ.S ⊔ (matrixField qbar g).map σ.ι := by
      rw [adjoinSet_eq]
      refine sup_le_sup_left (adjoin_le_iff.mpr ?_) _
      rintro _ ⟨k, rfl⟩
      refine ⟨x k, ?_, rfl⟩
      rw [← he]
      cases k with
      | none => exact matrixField_mem qbar g ⟨i, 0⟩ ⟨i, 0⟩
      | some k => exact matrixField_mem qbar g ⟨k, 0⟩ ⟨k, 1⟩
    obtain ⟨a, ha, χ, hc, _, he⟩ := ho.obstruction β (halg.mono_base hmle)
    obtain ⟨m, hm⟩ := char_eq χ hc
    rw [hm] at he
    apply hexc σ (a*β) (mul_ne_zero (by exact_mod_cast ha.ne') hβ) m
    simpa [exp_nat_mul] using he

end Finite

/-- Pass to a (possibly infinite) basis of the log space by finite character. -/
private theorem full_core (h : Obstruction)
    {ι : Type} [Nonempty ι] {x : Option ι → ℂ}
    (ht : x none = tatePeriod) (hi : LinearIndependent ℚ x)
    (hs : Submodule.span ℚ (range x) = logSpace) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) ∧
    (BasicExclusion → ∀ β : qbar, β ≠ 0 →
      Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (exp β))) := by
  classical
  let y := σ.ι ∘ x
  have hm (i) : x i ∈ logSpace :=
    hs ▸ Submodule.subset_span (mem_range_self _)
  have fin (t : Set (Option ι)) (hf : t.Finite) :
      AlgebraicIndependent σ.S (y ∘ (Subtype.val : t → _)) ∧
      (BasicExclusion → ∀ β : qbar, β ≠ 0 →
        Transcendental ↥(σ.S.adjoinSet (y '' t)) (σ.ι (exp β))) := by
    -- Enlarge the finite subset so it includes τ and one other log.
    let a : ι := Classical.ofNonempty
    let s := insert a (some ⁻¹' t)
    let : Fintype s :=
      ((hf.preimage (Option.some_injective _).injOn).insert a).fintype
    have : Nonempty s := ⟨a, mem_insert _ _⟩
    let g : Option s → Option ι := Option.map Subtype.val
    have hg : t ⊆ range g := by
      rintro (_ | i) hi'
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, mem_insert_of_mem _ hi'⟩, rfl⟩

    obtain ⟨hi', he⟩ := finite_core h (x := x ∘ g) ht (fun i => hm _)
      (hi.comp g (Option.map_injective Subtype.val_injective)) σ
    constructor
    · choose f hf using fun i : t => hg i.prop
      have eq : g ∘ f = Subtype.val := funext hf
      rw [← eq]
      exact hi'.comp f (Function.Injective.of_comp (f := g)
        (eq.symm ▸ Subtype.val_injective))
    · intro be β hβ halg
      refine he be β hβ (halg.mono_base (adjoinSet_mono le_rfl ?_))
      change y '' t ⊆ range (y ∘ g)
      exact (range_comp y g).symm ▸ image_mono hg
  refine ⟨algebraicIndependent_of_finite_type (fun t hf => (fin t hf).1), ?_⟩
  rw [logField_eq_adjoin hs, adjoin_map, ← adjoinSet_eq, ← range_comp]
  intro be β hβ halg
  obtain ⟨t, ht'⟩ := mem_acl_adjoinSet_range.mp (mem_acl.mpr halg)
  exact (fin t t.finite_toSet).2 be β hβ (mem_acl.mp ht')


public theorem LogAIScaled.assemblyStep.{u} : Obstruction → LogAIScaled.{u} := by
  intro h ι ℓ hm hi σ
  obtain ⟨_, _, x, ht, hi', hs⟩ := exists_logBasis
  let g := σ.ι.toLinearMap.restrictScalars ℚ
  exact ((full_core h ht hi' hs σ).1.of_linearIndependent
    (hi.map' g (LinearMap.ker_eq_bot.mpr σ.ι.injective)) (by
      intro i
      change g (ℓ i) ∈ Submodule.span ℚ (range (g ∘ x))
      rw [range_comp, ← Submodule.map_span, hs]
      exact ⟨_, hm i, rfl⟩))

public theorem ExpOverLogScaled.assemblyStep :
    Obstruction → BasicExclusion → ExpOverLogScaled := by
  intro h be β hβ σ
  obtain ⟨_, _, _, ht, hi, hs⟩ := exists_logBasis
  exact (full_core h ht hi hs σ).2 be β hβ

end OAI.NumberTheory.Transcendence.Exponential
