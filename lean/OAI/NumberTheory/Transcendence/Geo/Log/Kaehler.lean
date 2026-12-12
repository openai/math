module

public import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
public import Mathlib.RingTheory.Kaehler.Basic

/-! # Ordinary and strict relative differentials

The ordinary part of `Diff.rel` identifies with Kähler differentials.
For strict prelog maps, all relative differentials are ordinary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open KaehlerDifferential Function

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

section
variable {f : A →+* B} {φ : P.Hom Q f}

/-- An ordinary relative derivation admits a log enhancement in the strict case. -/
lemma IsOrd.rel_lift {C : Type*} [CommRing C] {g : B →+* C}
    {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N}
    (d : (rel φ).IsOrd g δ) (s : φ.IsStrict) :
    ∃ τ, (rel φ).IsDeriv g δ τ := by
  have l : LogPart P (g.comp f) (fun x => δ (f x)) (fun _ => 0) :=
    ⟨fun _ _ => (add_zero _).symm,fun x => (d.const ⟨_,rfl⟩).trans (smul_zero _).symm⟩
  obtain ⟨τ,h,h0⟩ := d.exists_logPart s l
  exact ⟨τ,d.combine h (by rintro _ ⟨x,rfl⟩; exact h0 x)⟩

/-- For a strict map, all relative differentials are ordinary. -/
lemma rel_ordinary_bijective (s : φ.IsStrict) :
    Bijective (rel φ).ordinary_allows.omegaMap := by
  obtain ⟨τ,d⟩ := (ordinary_isOrd.mp (rel φ).ordinary.isDeriv.isOrd).rel_lift s
  have e₁ : d.lift.comp (rel φ).ordinary_allows.omegaMap = .id :=
    triv_ext (by simp)
  have e₂ : (rel φ).ordinary_allows.omegaMap.comp d.lift = .id :=
    omega_ext_strict s (by simp) (by simp)
  have li : LeftInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₁
  have ri : RightInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₂
  exact ⟨li.injective,ri.surjective⟩

end

section

variable [Algebra A B]

/-- From Kähler to any differentials where the given base is constant. -/
lemma exists_ofKaehler {E : Diff Q} (h : ∀ x, E.dx (algebraMap A B x) = 0) :
    ∃ L : Ω[B⁄A] →ₗ[B] E.Omega, ∀ x, L (D A B x) = E.dx x := by
  let := Module.compHom E.Omega (algebraMap A B)
  have : IsScalarTower A B E.Omega := .of_algebraMap_smul fun _ _ => rfl
  let δ : Derivation A B E.Omega :=
    Derivation.mk' { E.dx with
      map_smul' := fun a x => show E.dx (a • x) = algebraMap A B a • E.dx x by
        rw [Algebra.smul_def, dx_mul, h, smul_zero, add_zero] }
      E.dx_mul
  exact ⟨δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D⟩

variable (φ : P.Hom Q (algebraMap A B))

lemma relKaehler_isOrd : (rel φ).IsOrd (RingHom.id B) (D A B) where
  add := map_add _
  mul := (D A B).leibniz
  const := by rintro _ ⟨x,rfl⟩; simp
  chain := False.elim

lemma exists_ordEquiv :
    ∃ e : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega, ∀ x, e (D A B x) = (rel φ).ordinary.dx x := by
  obtain ⟨L,h⟩ := exists_ofKaehler (fun x => (rel φ).ordinary.dx_const ⟨x,rfl⟩)
  have d := (relKaehler_isOrd φ).ordinary
  refine ⟨.ofLinearMap L d.lift ?_ ?_,h⟩
  · exact triv_ext (by simp [h])
  · apply Derivation.liftKaehlerDifferential_unique
    ext x
    change d.lift (L (D A B x)) = _
    rw [h, d.lift_dx]; rfl

/-- Kähler differentials identify with ordinary relative differentials. -/
def ordEquiv : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega :=
  (exists_ordEquiv φ).choose

@[simp] lemma ordEquiv_D (x) : ordEquiv φ (D A B x) = (rel φ).ordinary.dx x :=
  (exists_ordEquiv φ).choose_spec _

@[simp] lemma ordEquiv_symm_dx (x) : (ordEquiv φ).symm ((rel φ).ordinary.dx x) = D A B x :=
  (ordEquiv φ).symm_apply_eq.mpr (ordEquiv_D φ x).symm

/-- Kähler differentials map to relative differentials. -/
def toRel : Ω[B⁄A] →ₗ[B] (rel φ).Omega :=
  (rel φ).ordinary_allows.omegaMap.comp (ordEquiv φ).toLinearMap

@[simp] lemma toRel_D (x) : toRel φ (D A B x) = (rel φ).dx x := by simp [toRel]

variable {φ} (s : φ.IsStrict)

lemma toRel_bijective (s : φ.IsStrict) : Bijective (toRel φ) :=
  (rel_ordinary_bijective s).comp (ordEquiv φ).bijective

/-- Kähler differentials identify with relative differentials in the strict case. -/
def relEquiv (s : φ.IsStrict) : Ω[B⁄A] ≃ₗ[B] (rel φ).Omega :=
  .ofBijective _ (toRel_bijective s)

@[simp] lemma relEquiv_D (x) : relEquiv s (D A B x) = (rel φ).dx x := toRel_D φ x

@[simp] lemma relEquiv_symm_dx (x) : (relEquiv s).symm ((rel φ).dx x) = D A B x :=
  (relEquiv s).symm_apply_eq.mpr (relEquiv_D s x).symm

end

end OAI.NumberTheory.Transcendence.Diff
