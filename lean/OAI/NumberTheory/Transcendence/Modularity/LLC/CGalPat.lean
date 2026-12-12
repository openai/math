module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CES
public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.Modularity.CScalar

/-!
# Galois actions and Betti descriptions at full levels (spec)

Actions on parabolic cohomology at sufficiently fine principal levels,
in the arithmetic, cyclotomically twisted convention.
Conjugation swaps the two copies in the chosen ES isomorphism
(a sign absorbed into this isomorphism).

Connecting these actions via comparison to geometric étale cohomology
is for a separate file, in particular to give a lighter interface here
for Pat's downstream use.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Pat Arith
open scoped CScalar

structure GalPat (p : Nat.Primes) extends ES where
  adic (m : Lvl) : Representation ℤ_[p] GQ (Par (K m) ℤ_[p])
  mod (m : Lvl) : Representation (ZMod p) GQ (Par (K m) (ZMod p))
  cx (m : Lvl) : Representation ℂ GQ (Par (K m) ℂ)
  adic_pull {m n g} (h : Dom m n g) (σ x) :
    adic n σ (Par.pull g h.2 x) = Par.pull g h.2 (adic m σ x)
  mod_pull {m n g} (h : Dom m n g) (σ x) :
    mod n σ (Par.pull g h.2 x) = Par.pull g h.2 (mod m σ x)
  cx_pull {m n g} (h : Dom m n g) (σ x) :
    cx n σ (Par.pull g h.2 x) = Par.pull g h.2 (cx m σ x)
  mod_map (m σ x) :
    mod m σ (Par.map PadicInt.toZMod x) = Par.map PadicInt.toZMod (adic m σ x)
  cx_map (m σ x) :
    cx m σ (Par.map (algebraMap ℤ_[p] ℂ) x) = Par.map (algebraMap ℤ_[p] ℂ) (adic m σ x)
  es_conj (m x i) : es m (cx m conjQ x) i = es m x (i.rev)

/-- The multiplicity-space Galois action for each eigenpacket.
Used with a choice of `rho` in these bases. -/
def GalPat.Supports {p : Nat.Primes} (P : GalPat p) (rho : NF 0 → GR GQ ℂ) : Prop :=
  ∀ (f : NF 0) (m : Lvl) (x : Par (K m) ℂ),
    (∀ i, (P.es m x i).val ∈ f.space.toSubmodule) →
    ∀ σ i, P.es m (P.cx m σ x) i = ∑ j, rho f σ i j • P.es m x j

end OAI.NumberTheory.Transcendence.Modularity.LLC
