module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.LerayTest
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-!
# The weight filtration on Betti cohomology

For a cell `X` over a subfield of ℂ (via s):
`X.W s R i w` on `X.HB (Sp.pt s) R i`.
With rational coefficients this will be the weight filtration of
the mixed Hodge structure. There is no shift depending on i here:
w is absolute weight.

Definition via the constant sheaf: on the smooth basis use Leray
for the compactifications, shifted by décalage; extend to all
schemes as for de Rham. See `LerayTest` and `Test`. Cohomologically
this amounts to an image via comparisons. This file includes the
proof it's a submodule and monotone; does not include the proofs
of the comparison isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry


namespace OAI.NumberTheory.Transcendence

open Deligne

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg Cell.coh Cell.cohNat Cell.betSh

variable {K : Type} [Field K] (s : K →+* ℂ)

namespace Geo

abbrev anSites := topSites.pre (SFT.anFunctor (Sp.pt s))

def weightTest (A : Type) [AddCommGroup A] :
    FilTest ((anSites s).constants A).Rsections :=
  (snTest ((anSites s).constants A)).extended

lemma weightTest_increasing (A : Type) [AddCommGroup A] : (weightTest s A).Increasing :=
  (snTest_increasing _).extended


lemma weightTest_maps {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {t : K →+* ℂ} (a : A →+ B) (f : (anSites t).Map (anSites s)) :
    (weightTest s A).Maps (weightTest t B)
      (Coeffs.Arrow.const f (Cx.single.map 0 a)).rg :=
  (snTest_maps _).extended

lemma weightTest_maps_over {L : Type} [Field L] {t : L →+* ℂ}
    {A : Type} [AddCommGroup A] (σ : K →+* L)
    (f : ((anSites t).pre (SFT.baseChangeFunctor (Sp.map σ))).Map (anSites s)) :
    (weightTest s A).Maps ((weightTest t A).pre (SFT.baseChangeFunctor (Sp.map σ)).op)
      (Coeffs.Arrow.const f (.id (Cx.single 0 A))).rg :=
  (snTest_maps_over σ (A := (anSites s).constants A) (B := (anSites t).constants A)
    (Coeffs.Arrow.const f (.id (Cx.single 0 A)))).extended_over

end Geo

attribute [local irreducible] Geo.weightTest

namespace Cell
open Geo

/-- Weight filtration on Betti cohomology, using the canonical
singular-to-sheaf comparison. -/
def W (X : Cell (SchFT K)) (s : K →+* ℂ)
    (R : Type) [Ring R] (i w : ℤ) : Submodule R (X.HB (Sp.pt s) R i) where
  __ := ((weightTest s R).onCoh X i w).comap (X.betSh (SFT.anFunctor (Sp.pt s)) R i)
  smul_mem' r x hx := by
    change X.betSh (SFT.anFunctor (Sp.pt s)) R i (r • x) ∈ (weightTest s R).onCoh X i w
    rw [X.betSh_smul, ← Sites.Map.contra_id_smulMap]
    exact (weightTest_maps ..).onCoh hx


lemma mem_W_iff (X : Cell (SchFT K)) (s : K →+* ℂ) (R : Type) [Ring R] (i w : ℤ) (x) :
    x ∈ X.W s R i w ↔
      X.betSh (SFT.anFunctor (Sp.pt s)) R i x ∈ (weightTest s R).onCoh X i w :=
  Iff.rfl

lemma W_mono (X : Cell (SchFT K)) (s : K →+* ℂ) (R : Type) [Ring R] (i : ℤ) :
    Monotone (X.W s R i) :=
  fun _ _ h _ hx => (weightTest_increasing s R).onCoh h hx

attribute [irreducible] W

end Cell

end OAI.NumberTheory.Transcendence
