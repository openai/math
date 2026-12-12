module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult

/-!
# Multiplicity spaces in adelic holomorphic forms

Node for JL and LLC.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace GLAd

lemma splitHere_exists (q : Primes) :
    ∃ e : GLAd ≃ₜ* (Away {q} × GLq q),
      (∀ x, e.symm x = x.1.val * single q x.2) ∧
      (∀ g, (e g).1 = R.prAway GLq.K ({q} : Finset Primes) g) ∧
      (∀ g, (e g).2 = g q) := by
  unfold Away
  rw [Finset.coe_singleton]
  exact ⟨R.splitOne _ _, R.splitOne_symm _ _, R.splitOne_fst _ _, R.splitOne_snd _ _⟩

/-- One-place splitting, using the away subgroup indexed by a finset. -/
def splitHere (q : Primes) : GLAd ≃ₜ* (Away {q} × GLq q) :=
  (splitHere_exists q).choose

lemma splitHere_symm (q : Primes) (x) :
    (splitHere q).symm x = x.1.val * single q x.2 := (splitHere_exists q).choose_spec.1 x

@[simp] lemma splitHere_fst (q : Primes) (g) :
    (splitHere q g).1 = R.prAway GLq.K ({q} : Finset Primes) g :=
  (splitHere_exists q).choose_spec.2.1 g

@[simp] lemma splitHere_snd (q : Primes) (g) :
    (splitHere q g).2 = g q := (splitHere_exists q).choose_spec.2.2 g

end GLAd

abbrev A.onSplit (k : ℕ) (S : Finset Primes) :=
  (A.rep k).pull (GLAd.splitAway S).symm.toMonoidHom

abbrev A.onHere (k : ℕ) (q : Primes) :=
  (A.rep k).pull (GLAd.splitHere q).symm.toMonoidHom

class Multiplicity : Prop where
  occurs {m : ℕ} (S : Finset Primes) {σ : Rep.{0} ℂ (GLAd.Away S)}
      (hai : σ.IsAI)
      (hne : Nontrivial ((A.onSplit (m+2) S).mult σ)) :
    ∃ f : NF m, σ.IsEquiv (f.away S)
  ai {m : ℕ} (f : NF m) (S : Finset Primes) :
    ((A.onSplit (m+2) S).mult (f.away S)).IsAI
  hasFactor {m : ℕ} (f : NF m) (S : Finset Primes) (q : S) :
    ((A.onSplit (m+2) S).mult (f.away S)).HasFactor
      (MonoidHom.mulSingle _ q) (f.loc q)
  here {m : ℕ} (f : NF m) (q : Primes) :
    ((A.onHere (m+2) q).mult (f.away {q})).IsEquiv (f.loc q)

  -- No split syntax needed for the following support statement.
  space {m : ℕ} (f : NF m) (S : Finset Primes)
      (x : (f.away S).Hom' ((A.rep (m+2)).res' (GLAd.Away S))) (v) :
    x v ∈ f.space

end OAI.NumberTheory.Transcendence.Modularity
