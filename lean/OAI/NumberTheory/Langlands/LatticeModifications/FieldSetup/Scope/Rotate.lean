module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.PlaceTower
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

/-!
# Rotating a scope

Compatibility for split visitors. At split primes a place pins an embedding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

lemma rotated_place (l' : S.Scope p) (σ : Gal(S.E/ℚ))
    (h : ∀ x, l'.τ (σ x) = l.τ x) :
    l'.v.val = σ • l.v.val := by
  apply Place.finite.inj
  rw [← Place.smul_finite]
  apply Place.ext
  intro x
  rw [Place.abv_smul, ← l'.norm, ← l.norm, ← h, AlgEquiv.apply_symm_apply]

lemma decomp_split (hl : l.theta = 1) :
    l.v.val.decomp ℚ = ⊥ := by
  apply le_bot_iff.mp
  intro g hg
  obtain ⟨i,rfl⟩ := (l.decomp_iff g).mp hg
  simp [hl]

private lemma exists_rotated (l' : S.Scope p) :
    ∃ g : Gal(S.E/ℚ), ∀ x, l'.τ (g x) = l.τ x := by
  let := l'.τ.toAlgebra
  exact ⟨l.τ.restrictNormal' S.E, l.τ.restrictNormal_commutes _⟩

lemma rotated_split (hl : l.theta = 1) (l' : S.Scope p) (σ : Gal(S.E/ℚ))
    (h : l'.v.val = σ • l.v.val) :
    ∀ x, l'.τ (σ x) = l.τ x := by
  obtain ⟨g,hg⟩ := l.exists_rotated l'
  have hs : g⁻¹ * σ ∈ l.v.val.decomp ℚ := by
    rw [FinPlace.mem_decomp, mul_smul, inv_smul_eq_iff, ← h]
    exact l.rotated_place l' g hg
  rw [l.decomp_split hl, Subgroup.mem_bot, inv_mul_eq_one] at hs
  exact hs ▸ hg

lemma cast_split' (hl : l.theta = 1)
    (P : PlaceTower) (l' : S.Scope p) :
    l'.τ = P.cast S.split l'.v := by
  let l'' := { l' with τ := P.cast S.split l'.v, norm := P.norm_cast S.split _ }
  obtain ⟨g,hg⟩ := l.exists_rotated l'
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  exact (hg x).trans (l.rotated_split hl l'' g (l.rotated_place l' g hg) x).symm

lemma cast_split (hl : l.theta = 1) (P : PlaceTower) :
    l.τ = P.cast S.split l.v :=
  l.cast_split' hl P l

end LatticeModifications.FieldSetup.Scope

end OAI.NumberTheory.Langlands
