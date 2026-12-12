module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericRank
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PullbackComponents
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Degree on a lifted sheet and on further covers

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems MvPolynomial

variable {W Z Y H : Hall} {σ : Type}

attribute [local instance] algebraMvPolynomial in
private lemma etale_map (b : Hom Y Z) :
    (map (σ := σ) (IntermediateField.inclusion b.le).toRingHom).Etale := by
  let := (IntermediateField.inclusion b.le).toAlgebra
  have e : (algebraMap Z.E Y.E).Etale :=
    OAI.NumberTheory.Transcendence.MixedTate.BG.et_cancel (etale_nf Z.E) (by rw [← IsScalarTower.algebraMap_eq]; exact etale_nf _)
  exact RingHom.Etale.isStableUnderBaseChange Z.E Y.E (MvPolynomial σ Z.E) (MvPolynomial σ Y.E) e

variable {w : Hom H W} {f : Hom Z W} {b : Hom Y Z} {u : Hom Y H}
variable {m D : ℕ}

lemma Corner.colored (cor : Corner w f u b)
    (hw : w.ψ.Etale) (k : Colors w.ψ D)
    (x : σ → Z.A)
    (he : (aeval (R := Z.E) x).toRingHom.Etale)
    (hc : Colors (aeval (R := Z.E) x).toRingHom m) :
    let g := (aeval (R := Y.E) (b.ψ ∘ x)).toRingHom
    g.Etale ∧ Colors g (m*D) := by
  intro g
  have sq : g.comp (map (IntermediateField.inclusion b.le).toRingHom) =
      b.ψ.comp (aeval (R := Z.E) x).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [g,b.comm]
    · intro i
      simp [g]
  refine ⟨OAI.NumberTheory.Transcendence.MixedTate.BG.et_cancel (etale_map b) (sq.symm ▸ etale_comp he (cor.etale hw)), ?_⟩
  intro F _ _
  obtain ⟨c,h⟩ := hc F
  obtain ⟨d,h'⟩ := k F
  refine ⟨fun p => finProdFinEquiv (c (p.comp b.ψ), d (p.comp u.ψ)), fun p q e v => ?_⟩
  obtain ⟨l,r⟩ := Prod.mk.inj (finProdFinEquiv.injective v)
  have b_eq : p.comp b.ψ = q.comp b.ψ := h _ _ (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← sq, ← RingHom.comp_assoc, e,
      RingHom.comp_assoc]) l
  have comm : u.ψ.comp w.ψ = b.ψ.comp f.ψ := congrArg Hom.ψ cor.comm
  have u_eq : p.comp u.ψ = q.comp u.ψ := h' _ _ (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, comm, ← RingHom.comp_assoc, b_eq,
      RingHom.comp_assoc]) r
  refine cor.hom_ext ?_ u_eq b_eq
  exact RingHom.ext fun c => by simpa [g] using RingHom.congr_fun e (C c)

variable {ι : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {e : Equations idx}

lemma Equations.Face.colored {E A : Type} [Field E] [CharZero E]
    [CommRing A] [Algebra E A] {a : ι → A} (h : e.Face E a) :
    (aeval (R := E) (a ∘ idx)).toRingHom.Etale ∧
    Colors (aeval (R := E) (a ∘ idx)).toRingHom e.degree := by
  obtain ⟨_,_,par,_,_,-,le⟩ := h.facts.faceted
  have sq : (aeval (R := E) (a ∘ idx)).toRingHom =
      (algebraMap (e.U E) A).comp (algebraMap (MvPolynomial σ E) (e.U E)) := by
    apply ringHom_ext
    · intro c
      exact (aeval_C _ _).trans ((IsScalarTower.algebraMap_apply E (e.U E) A c).trans
        (congrArg _ (IsScalarTower.algebraMap_apply E (MvPolynomial σ E) (e.U E) c)))
    · intro i
      exact (aeval_X _ _).trans (par i).symm
  rw [sq]
  let t := e.D.map (algebraMap ℤ E)
  have := h.domain
  have := h.solves.good.domain E
  refine ⟨etale_comp (RingHom.etale_algebraMap.mpr (.of_isLocalizationAway t))
    (RingHom.etale_algebraMap.mpr inferInstance), ?_⟩
  intro F _ _
  obtain ⟨c,hc⟩ := Colors.of_finite le F
  exact ⟨c, fun _ _ v => hc _ _ (IsLocalization.ringHom_ext (Submonoid.powers t) v)⟩

theorem Corner.ceiling (cor : Corner w f u b)
    (hw : w.ψ.Etale) (k : Colors w.ψ D)
    {g : ι → W.A} (base : BaseComponent g e f)
    (T : Type) [CommRing T] [Nontrivial T] [Algebra Y.E T] [Algebra Y.A T]
    [IsScalarTower Y.E Y.A T] [Module.Finite Y.A T] [Algebra.Etale Y.A T] :
    let n := sheetDegree Y.E (algebraMap Y.A T ∘ b.ψ ∘ f.ψ ∘ g ∘ idx)
    0 < n ∧ n ≤ e.degree * D * Module.finrank Y.A T := by
  let y := b.ψ ∘ f.ψ ∘ g ∘ idx
  obtain ⟨he,hc⟩ := base.2.colored
  obtain ⟨ey,cy⟩ := cor.colored hw k _ he hc
  let t := aeval (R := Y.E) (algebraMap Y.A T ∘ y)
  let := t.toAlgebra
  have sq : t.toRingHom = (algebraMap Y.A T).comp (aeval (R := Y.E) y).toRingHom := by
    apply ringHom_ext
    · simp [t, ← IsScalarTower.algebraMap_apply]
    · simp [t]
  have : Algebra.Etale (MvPolynomial σ Y.E) T := show t.toRingHom.Etale by
    rw [sq]
    exact etale_comp ey (RingHom.etale_algebraMap.mpr inferInstance)
  apply Colors.bounds
  change Colors t.toRingHom _
  rw [sq]
  exact cy.comp (Colors.of_finite le_rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
