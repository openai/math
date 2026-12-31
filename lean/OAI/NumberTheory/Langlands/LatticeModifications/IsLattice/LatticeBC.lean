module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lattice
public import OAI.NumberTheory.Langlands.SpanMap

import OAI.NumberTheory.Langlands.IsBC.SMul
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Base change of a lattice

Inside the ambient module after base change, the lattice also base changes,
provided the updated leg remains regular. To rule out newly introduced
relations, compare after inverting the leg.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}
variable {R' B' : Type} [CommRing R'] [CommRing B']
variable {V' : Type} [AddCommGroup V'] [Module R' V']
variable {z' : R'} {π' : R' →+* B'} {L' M' : Submodule R' V'}
variable {σ : R →+* R'} {τ : B →+* B'} {f : V →ₛₗ[σ] V'}

namespace IsLattice

/-- Semilinear extension to the ambient module. -/
lemma exists_extension (hl : IsLattice z n L)
    (hz' : Function.Bijective (fun x : V' ↦ σ z • x))
    (g : L →ₛₗ[σ] V') : ∃ u : V →ₛₗ[σ] V', ∀ x : L, u x = g x := by
  let := Module.compHom V' σ
  let g₀ : L →ₗ[R] V' := { g with map_smul' := g.map_smulₛₗ }
  have hz : ∀ x : Submonoid.powers z, IsUnit ((algebraMap R (Module.End R V')) x) := by
    rintro ⟨_, k, rfl⟩
    simp only [map_pow]
    exact ((Module.End.isUnit_iff _).mpr hz').pow k
  have := hl.localized
  let u := IsLocalizedModule.lift (Submonoid.powers z) L.subtype g₀ hz
  exact ⟨{ u with map_smul' := u.map_smul },
    IsLocalizedModule.lift_apply (Submonoid.powers z) L.subtype g₀ hz⟩

lemma isBC (hl : IsLattice z n L) (hf : IsBC f) (hz : IsRegular (σ z)) :
    IsBC (spanMapRestrict f L) := by
  have hb := isBC_toChange σ L
  rw [hb.iff_bijective_lift]
  refine ⟨?_, hb.surjective_lift spanMap_spanMapRestrict⟩

  let S := Submonoid.powers (σ z)
  let i := LocalizedModule.mkLinearMap S (Change σ L)
  obtain ⟨u, hu⟩ := hl.exists_extension
    ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units i
      (⟨σ z, Submonoid.mem_powers _⟩ : S)))
    (i.comp (toChange σ L))

  let g := (hf.lift u).comp (spanMap f L).subtype
  have hi : g.comp (hb.lift (spanMapRestrict f L)) = i :=
    hb.ext (by simp [g, hu])
  intro x y e
  have ex : i x = i y := by rw [← hi]; exact congrArg g e
  obtain ⟨s, es⟩ := IsLocalizedModule.exists_of_eq (S := S) ex
  have := (hl.hasRank.baseChange hb).projective
  have hs : IsRegular (s : R') := by
    obtain ⟨_, k, rfl⟩ := s
    exact hz.pow k
  exact hs.isSMulRegular es

lemma isBC_restrict (hl : IsLattice z n L) (hf : IsBC f) (hz : IsRegular (σ z))
    (e : spanMap f L = L') :
    IsBC (f.restrict (p := L) (q := L') (fun _ hx ↦ e ▸ mem_spanMap hx)) := by
  subst L'
  exact hl.isBC hf hz

lemma spanMap (hl : IsLattice z n L) (hf : IsBC f) (hz : IsRegular (σ z)) :
    IsLattice (σ z) n (spanMap f L) where
  invertible := hf.bijective_smul hl.invertible
  hasRank := hl.hasRank.baseChange (hl.isBC hf hz)
  spans := by
    intro x
    induction x using hf.inductionOn with
    | mem x =>
      obtain ⟨k, hk⟩ := hl.spans x
      exact ⟨k, by rw [← map_pow, ← f.map_smulₛₗ]; exact mem_spanMap hk⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      refine ⟨i+j, ?_⟩
      rw [pow_add, smul_add]
      exact add_mem (by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hi)
        (by rw [mul_smul]; exact Submodule.smul_mem _ _ hj)
    | smul s x hx =>
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, by rw [smul_comm]; exact Submodule.smul_mem _ _ hk⟩

end IsLattice
end OAI.NumberTheory.Langlands.LatticeModifications
