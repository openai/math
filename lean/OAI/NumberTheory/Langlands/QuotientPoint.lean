module

public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import OAI.NumberTheory.Langlands.Submodule

/-!
# Quotient bundles on an affine scheme

`QuotientPoint R M r` parametrizes rank-`r` locally free quotients of `M`,
using kernels so equality requires no transport of modules. `map` is pullback.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- A rank-`r` quotient bundle on an affine scheme. -/
@[ext]
structure QuotientPoint (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (r : ℕ) where
  kernel : Submodule R M
  hasRank : HasRank R (M ⧸ kernel) r

namespace QuotientPoint

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {r : ℕ} {f : M →ₛₗ[σ] N}

/-- Base change of a quotient. -/
def map (hf : IsBC f) (x : QuotientPoint R M r) : QuotientPoint S N r :=
  ⟨spanMap f x.kernel, x.hasRank.baseChange (hf.mapQ _)⟩

lemma kernel_map (hf : IsBC f) (x : QuotientPoint R M r) :
    (map hf x).kernel = spanMap f x.kernel := rfl

@[simp]
lemma map_id (x : QuotientPoint R M r) : map IsBC.id x = x :=
  QuotientPoint.ext spanMap_id

variable {T P : Type} [CommRing T] [AddCommGroup P] [Module T P]
variable {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

lemma map_comp {g : N →ₛₗ[τ] P} (hg : IsBC g) (hf : IsBC f) (x : QuotientPoint R M r) :
    map (hg.comp hf) x = map hg (map hf x) :=
  QuotientPoint.ext (spanMap_comp ..)

end QuotientPoint

end OAI.NumberTheory.Langlands
