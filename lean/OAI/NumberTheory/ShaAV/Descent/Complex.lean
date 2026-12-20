module

public import OAI.NumberTheory.ShaAV.Statement.Points
public import OAI.NumberTheory.ShaAV.Twist.Action

/-!
# Realizing embeddings into the ambient field

Given an embedding `i` of the algebraic closure into ℂ, we restrict
automorphisms of ℂ to the algebraic closure. We use this to inflate
cocycles, following `ShaFiniteness.Descent`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

/-- Range as ambient subfield. -/
def image (f : K →ₐ[k] ℂ) : Amb :=
  f.fieldRange.toSubfield.toIntermediateField (SubfieldClass.ratCast_mem _)

instance (f : K →ₐ[k] ℂ) [NumberField K] : NumberField (image f) :=
  NumberField.of_ringEquiv _ _ (AlgEquiv.ofInjective f f.injective).toRingEquiv

def gEquiv (f : K →ₐ[k] ℂ) (g : fixer (image f)) : ℂ ≃ₐ[k] ℂ :=
  { g.val with commutes' x := g.property _ ⟨_, f.commutes x⟩ }

/-- Ambient action on points. -/
def ambient (A : AbVar k) (f : K →ₐ[k] ℂ) :
    GAction (image f) (A.Point ℂ) where
  act g := A.map (gEquiv f g).toAlgHom
  act_one := A.map_id
  act_mul g h := A.map_comp (gEquiv f g).toAlgHom (gEquiv f h).toAlgHom
  act_add g := map_add (A.map (gEquiv f g).toAlgHom)

lemma ambient_descent (A : AbVar k) (f : K →ₐ[k] ℂ) (P : A.Point ℂ) :
    (∀ g, (ambient A f).act g P = P) ↔ ∃ Q, A.map f Q = P := by
  constructor
  · intro h
    apply spec_descent_of_fixed (X := A.sch) f (fun g => (gEquiv f g).toAlgHom) _ P h
    intro x hx
    exact (mem_iff_fixed (K := image f)).mpr fun g hg => hx ⟨g, hg⟩
  · rintro ⟨Q, rfl⟩ g
    have h : (gEquiv f g).toAlgHom.comp f = f :=
      AlgHom.ext fun x => g.property _ ⟨x, rfl⟩
    change A.map (gEquiv f g).toAlgHom (A.map f Q) = _
    rw [← A.map_comp, h]

variable (i : AlgebraicClosure K →ₐ[k] ℂ)

abbrev base := i.comp (toClosure k K)

/-- Image number field. -/
abbrev ground := image (base i)

lemma exists_cut (g : fixer (ground i)) : ∃ σ : GK K, ∀ x, i (σ x) = g.val (i x) :=
  embeddings_differ i ((gEquiv (base i) g).toAlgHom.comp i) fun x =>
    (g.property _ ⟨x, rfl⟩).symm

/-- Restriction to the algebraic closure. -/
def cut : fixer (ground i) →* GK K :=
  MonoidHom.mk' (fun g => (exists_cut i g).choose) fun g h => by
    ext x
    apply (show Function.Injective i from i.injective)
    rw [AlgEquiv.mul_apply, (exists_cut i g).choose_spec, (exists_cut i h).choose_spec]
    exact (exists_cut i (g*h)).choose_spec x

lemma cut_apply (g) (x) : i (cut i g x) = g.val (i x) := (exists_cut i g).choose_spec x

lemma cut_surjective [NumberField K] : Function.Surjective (cut i) := by
  intro σ
  haveI : Countable (AlgebraicClosure K) := by
    haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K _
    exact countable_alg _
  obtain ⟨g, hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair i.toRingHom (i.toRingHom.comp σ.toRingHom)
  change ∀ x, g (i x) = i (σ x) at hg
  have h : g ∈ fixer (ground i) := by
    rintro _ ⟨x, rfl⟩
    exact (hg _).trans (congrArg i (σ.commutes x))
  refine ⟨⟨g, h⟩, ?_⟩
  ext x
  exact i.injective ((cut_apply _ _ _).trans (hg x))

variable {L : Type} [Field L] [Algebra k L] (j : AlgebraicClosure L →ₐ[k] ℂ)

/-- Align lifts over a given embedding. -/
lemma compatible (q : K →ₐ[k] L) (h : (base j).comp q = base i) :
    ∃ f : Lift k K L, f.base = q ∧ j.comp f.top = i := by
  let f := Lift.of q
  obtain ⟨σ, hσ⟩ := embeddings_differ (j.comp f.top) i (by
    intro x
    rw [AlgHom.comp_apply, f.comm]
    exact DFunLike.congr_fun h x)
  exact ⟨⟨q, f.top.comp (galHom k σ),
    fun x => (congrArg f.top (σ.commutes x)).trans (f.comm x)⟩, rfl, AlgHom.ext hσ⟩

lemma cut_compatible (f : Lift k K L) (h : j.comp f.top = i)
    (g : fixer (ground i)) (hg : g.val ∈ fixer (ground j)) :
    f.res (cut j ⟨g.val, hg⟩) = cut i g := by
  ext x
  apply (show Function.Injective i from i.injective)
  rw [cut_apply]
  rw [← DFunLike.congr_fun h x, ← DFunLike.congr_fun h (f.res _ x), AlgHom.comp_apply,
    f.res_spec, cut_apply]
  rfl

end SAV.Descent
