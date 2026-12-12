module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Frob.Compat
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-!
# Compatibility with Frobenius of good models

Auxiliary corroboration: at any prime p, for a cell over ℚ and a
smooth projective (termwise) ℤp-model, the p-adic representation is
crystalline. Under our p-adic period comparison, Frobenius on the
de Rham space from D_cris agrees with the rationalization from the
integral model, obtained via crystalline operations on de Rham of
the lift as formalized here (see also Deep/Frob).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Cell Deep Arith.Local Crys

/-- Frobenius on de Rham cohomology computed two ways. -/
structure ActualCr (pp : PP) : Prop where
  /-- There exists o satisfying `pp.Absolute o`. In particular, for
  every good model, there is an integrated `pp.RationalPhi o`: it gives
  the operator on integral de Rham pulling back as Frobenius at each
  finite thickness via o, as well as an agreeing rational operator. -/
  absolute : pp.Crystalline
  /-- Now if we have a cell X over ℚ with frames, and a good model
  for its ℚp realization, the system is crystalline and we have
  the claimed base change of de Rham cohomologies matching any such
  Frobenius. -/
  model (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    {X : Cell (SchFT ℚ)} {s : ℚ →+* ℂ} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames s i n)
    {Y : Cell (SchFT ℚ_[p])} {g : Along Y X (Sp.map (algebraMap ℚ ℚ_[p]))}
    (hg : g.IsCart)
    {J : Type} [SmallCategory J] {A : Cell J} {D : J ⥤ SchFT ℤ_[p]}
    {a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    (ha : a.IsCart) (hD : Good D) :
    (r.sys pp ⊥).Crystalline p ι ∧
    IsBC (algebraMap ℤ_[p] ℚ_[p]) (PP.toGeneric a i) ∧
    ∃ d : Module.Basis n ℚ_[p] (Y.HD i),
      (∀ j, d j = g.pullD i (r.d j)) ∧
      ∀ (o : Op) (φ : pp.RationalPhi o a i),
        ((r.sys pp ⊥).cr pPhi p ι).val =
          (LinearMap.toMatrix d d φ.φ).map ((pEmbedAlg p ι).comp (algebraMap _ _))

def ActualCr.Theorem : Prop :=
  ∀ (pp : PP) [pp.Model], ActualCr pp

end OAI.NumberTheory.Transcendence.MumfordTate
