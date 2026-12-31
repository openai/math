module

public import OAI.NumberTheory.Langlands.PlacesAction
public import OAI.NumberTheory.Langlands.Place.DecompGal
public import OAI.NumberTheory.Langlands.LocalGalois
import OAI.NumberTheory.Langlands.RingHom.Gal.Aut

/-!
# The decomposition group as a local Galois group

We'll use `open scoped OAI.NumberTheory.Langlands.Place.CompAlgebra` here. For explicit
(non-typeclass) extensions see `DecompGal`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Place

open Langlands

open scoped CompAlgebra

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (v : Place K) (w : Place L)
  [h : Fact (w.restrict (algebraMap K L) = v)]

omit [NumberField K] in
private lemma stab (σ : w.decomp K) :
    w.restrict ((RingHom.galEquiv K L).symm σ).toRingHom = w :=
  (w.mem_decomp_iff _).mp σ.property

private def li (σ : w.decomp K) : Gal(w.Comp/v.Comp) :=
  RingHom.galEquiv v.Comp w.Comp (liftGal h.out _ (stab w σ))

private lemma li_alg (σ : w.decomp K) (x) :
    li v w σ (algebraMap L _ x) = algebraMap L _ (σ.1 x) :=
  liftGal_algebraMap h.out _ (stab w σ) x

lemma aut_ext {s t : Gal(w.Comp/v.Comp)}
    (he : ∀ x, s (algebraMap L _ x) = t (algebraMap L _ x)) : s = t := by
  have hc (s : Gal(w.Comp/v.Comp)) : Continuous s :=
    ((RingHom.galEquiv v.Comp w.Comp).symm s).continuous_local (continuous_map _ h.out)
  exact AlgEquiv.ext (w.comp_ext (hc _) (hc _) he)

/-- Embedding of the stabilizer into the local Galois group (even for
non-Galois extensions). -/
def decompLift : w.decomp K →* Gal(w.Comp/v.Comp) where
  toFun := li v w
  map_one' := aut_ext v w (li_alg v w 1)
  map_mul' σ τ := aut_ext v w (fun x => by
    rw [AlgEquiv.mul_apply, li_alg, li_alg, li_alg]
    rfl)

lemma decompLift_algebraMap (σ : w.decomp K) (x) :
    decompLift v w σ (algebraMap L _ x) = algebraMap L _ (σ.1 x) :=
  li_alg ..

lemma decompLift_injective : Function.Injective (decompLift v w) := by
  intro σ τ h
  apply Subtype.ext
  ext x
  apply (algebraMap L w.Comp).injective
  rw [← decompLift_algebraMap v, ← decompLift_algebraMap v, h]

variable [IsGalois K L]

lemma decompLift_surjective : Function.Surjective (decompLift v w) := by
  intro t
  have hf : (algebraMap K L).IsGalois := by simp [‹IsGalois K L›]
  let t' := (RingHom.galEquiv v.Comp w.Comp).symm t
  let σ := decompGal hf h.out t'
  have hs : RingHom.galEquiv K L σ ∈ w.decomp K :=
    (w.mem_decomp_iff _).mpr (restrict_decompGal hf h.out t')
  exact ⟨⟨_, hs⟩, aut_ext v w (fun x =>
    (decompLift_algebraMap ..).trans (algebraMap_decompGal hf h.out t' x))⟩

/-- Local lift as an isomorphism. -/
def decompEquiv : w.decomp K ≃* Gal(w.Comp/v.Comp) :=
  MulEquiv.ofBijective (decompLift v w) ⟨decompLift_injective v w, decompLift_surjective v w⟩

lemma decompEquiv_apply (σ : w.decomp K) :
    decompEquiv v w σ = decompLift v w σ := by rfl

lemma decompEquiv_algebraMap (σ : w.decomp K) (x) :
    decompEquiv v w σ (algebraMap L _ x) = algebraMap L _ (σ.1 x) :=
  decompLift_algebraMap ..

lemma algebraMap_decompEquiv_symm (t : Gal(w.Comp/v.Comp)) (x) :
    algebraMap L _ ((decompEquiv v w).symm t |>.val x) = t (algebraMap L _ x) := by
  rw [← decompEquiv_algebraMap v, MulEquiv.apply_symm_apply]

lemma card_decomp :
    Nat.card (w.decomp K) = Module.finrank v.Comp w.Comp :=
  haveI := LocalFld.finiteDimensional v.Comp w.Comp
  (Nat.card_congr (decompEquiv v w).toEquiv).trans (IsGalois.card_aut_eq_finrank _ _)

end OAI.NumberTheory.Langlands.Place
