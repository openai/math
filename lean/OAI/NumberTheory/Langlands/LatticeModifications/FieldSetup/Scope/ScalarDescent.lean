module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms
public import OAI.ArithmeticGeometry.Langlands.CpUnram.TauNR
import OAI.NumberTheory.Langlands.Witt.FrobFixed

/-! Descent of simultaneous scalars. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

def wint : l.v.val.Comp →ₐ[ℚ_[p.val]] CpUnram p :=
  CpUnram.tauNR l.v l.τ l.norm l.unram

lemma isometry_wint : Isometry l.wint :=
  CpUnram.isometry_tauNR _ _ _ _

def sender : S.E →+* CpUnram p :=
  l.wint.toRingHom.comp (algebraMap _ _)

lemma theta_sender (x) :
    CpUnram.theta p (l.sender x) = algebraMap (QpBar p) _ (l.τ x) :=
  CpUnram.theta_tauNR ..

lemma frob_sender (x) :
    Laurent.frob (l.sender x) = l.sender (l.theta x) :=
  CpUnram.frob_tauNR ..

def sound (σ : S.Emb) : (l.above σ).1.Comp →ₐ[ℚ_[p.val]] CpUnram p :=
  let f : (l.above σ).1.Comp →+* l.v.val.Comp := S.up l.v σ
  l.wint.comp
    ⟨f, by
      have hc : Continuous f := Place.continuous_map ..
      intro x
      change f (algebraMap _ _ x) = _
      induction x using (Padic.denseRange_ratCast _).induction_on with
      | hp => exact isClosed_eq (hc.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
      | ih => rw [map_ratCast, map_ratCast, map_ratCast]⟩

lemma isometry_sound (σ : S.Emb) : Isometry (l.sound σ) :=
  l.isometry_wint.comp (Place.isometry_map _ _)

lemma sound_rat (σ : S.Emb) (x : F) :
    l.sound σ (algebraMap _ _ x) = l.sender (σ x) :=
  congrArg l.wint (Place.map_algebraMap ..)

private lemma interpolate (x : S.Emb → CpUnram p) :
    ∃! c : BI F → CpUnram p, ∀ σ : S.Emb,
      (∑ j, l.sender (σ (basis F j)) * c j) = x σ := by
  let g := GeneralLinearGroup.map l.sender S.coeff
  let y i := x (S.idxEmb i)
  refine ⟨(g⁻¹).val *ᵥ y, ?_, ?_⟩
  · intro σ
    obtain ⟨i,rfl⟩ := S.idxEmb.surjective σ
    change (g.val *ᵥ ((g⁻¹).val *ᵥ y)) i = y i
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro c hc
    have : g.val *ᵥ c = y := funext fun i => hc (S.idxEmb i)
    rw [← this, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

lemma descend_sound (x : S.Emb → CpUnram p)
    (hx : ∀ σ, Laurent.frob (x σ) = x (l.perm σ)) :
    ∃ y : Π v : AbovePrime F p, v.1.Comp, ∀ σ, l.sound σ (y (l.above σ)) = x σ := by
  obtain ⟨c,hc,hc'⟩ := interpolate l x
  have hf : (fun i => Laurent.frob (c i)) = c := by
    refine hc' _ fun σ => ?_
    obtain ⟨σ,rfl⟩ := l.perm.surjective σ
    rw [← hx, ← hc σ, map_sum]
    simp_rw [map_mul, frob_sender, perm_apply]
  choose a ha using fun i => (Laurent.frob_fixed_iff (c i)).mp (congrFun hf i)
  refine ⟨fun _ => ∑ i, algebraMap F _ (basis F i) * algebraMap _ _ (a i), fun σ => ?_⟩
  rw [map_sum]
  simp_rw [map_mul, sound_rat, AlgHom.commutes, ha]
  exact hc σ

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
