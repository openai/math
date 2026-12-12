module

public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.Basic

/-! # Representations for maps, submodules, quotients and localizations

`ERep` for a `Submodule` is via a list of generators (so in particular only
fg submodules can be represented). Operations on quotient modules or rings
typically do not require this data.

`ERep` for a `RingHom` is via the underlying function. This does not in
itself provide any effective control of finite presentations; when working
with a finitely presented ring extension we may also need a list of generators
and relations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S M : Type*}

instance repRingHom [NonAssocSemiring R] [NonAssocSemiring S] [ERep R] [ERep S] :
    ERep (R →+* S) := .via fun f => ⇑f

instance repSubmodule [Semiring R] [AddCommMonoid M] [Module R M] [ERep M] :
    ERep (Submodule R M) :=
  .image fun l : List M => Submodule.span R {x | x ∈ l}

instance repModQuot [Ring R] [AddCommGroup M] [Module R M] [ERep M] (p : Submodule R M) :
    ERep (M ⧸ p) := .image Submodule.Quotient.mk

instance repLocalization [CommMonoid M] [ERep M] (s : Submonoid M) :
    ERep (Localization s) :=
  .image fun p : M × s => Localization.mk p.1 p.2

end OAI.NumberTheory.Transcendence.Effective
