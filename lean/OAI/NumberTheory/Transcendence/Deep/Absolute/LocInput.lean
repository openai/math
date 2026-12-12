module

public import Mathlib.RingTheory.Localization.Away.Basic
public import OAI.NumberTheory.Transcendence.Deep.Tray.Locality
public import OAI.NumberTheory.Transcendence.Deep.Absolute.NQiso

/-! Inverting integers on U. -/

public section

namespace OAI.NumberTheory.Transcendence

lemma NIso.of_isLocalized {p : ℕ} {R M N : Type*} [CommSemiring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] {f : M →ₗ[R] N}
    (h : IsLocalizedModule (Submonoid.powers (p : R)) f) :
    NIso p f.toAddMonoidHom where
  inj x hx := by
    obtain ⟨⟨_, i, rfl⟩, e⟩ := h.exists_of_eq (hx.trans (map_zero f).symm)
    exact ⟨i, by simpa [Submonoid.mk_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using e⟩
  surj y := by
    obtain ⟨⟨x, _, i, rfl⟩, e⟩ := h.surj y
    exact ⟨i, x, by simpa [Submonoid.mk_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using e.symm⟩

namespace Tray.U

universe b u v u' v'

lemma locN [ConstLocality.{b,u,v,u',v',b}]
    {B : Tray.{b}} (p : ℕ) {L : ℕ∞} (hs : B.Safe L)
    {P : PLRing.{u,v}} {Q : PLRing.{u',v'}}
    {f : B.res.Hom P} {g : B.res.Hom Q}
    (φ : P.Hom Q) (hφ : φ.log.IsStrict)
    (hl : letI := φ.ring.toAlgebra; IsLocalization.Away (p : P.A) Q.A)
    (h : φ.comp f = g.comp (Hom.id B).res) :
    (map (le_refl L) _ _ h).cx.NQiso p := by
  have h' : φ.comp f = g := by rw [h, Hom.id_res]; rfl
  intro n
  have loc := ConstLocality.isLocalized (.id _) φ h' (Submonoid.powers p)
    (by rw [Submonoid.map_powers, map_natCast]; exact hl) hφ hs n
  let := cxScalar L f (.id _)
  let := cxScalar L g (.id _)
  exact NIso.of_isLocalized loc

end Tray.U
end OAI.NumberTheory.Transcendence
