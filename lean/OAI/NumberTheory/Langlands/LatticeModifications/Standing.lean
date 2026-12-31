module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*} {U : UFrame I} {V : UFrame J}

lemma FieldSetup.Scope.Quake.Legal.openQuake {q : l.Quake} (h : q.Legal) :
    q.Open := h.orders

namespace Station

/-- The limiting venue resolves on active slots of A. No largeness built in. -/
def Resolved (r : Station I l y) (A : Badges) : Prop :=
  ∀ z ∈ A.slots, (r.v0.quake z).Resolved

/-- Halo hypothesis at limiting venue. No largeness built in. -/
def Halo (r : Station I l y) (A : Badges) : Prop :=
  ∀ z ∈ A.slots, (r.v0.quake z).Halo

variable {r : Station I l y} {A B : Badges}

lemma Resolved.mono (h : r.Resolved A) (sub : B ⊆ A) : r.Resolved B :=
  fun _ hz => h _ (Finset.image_subset_image sub hz)

lemma Halo.mono (h : r.Halo A) (sub : B ⊆ A) : r.Halo B :=
  fun _ hz => h _ (Finset.image_subset_image sub hz)

lemma Halo.resolved (h : r.Halo A) : r.Resolved A := fun _ hz => (h _ hz).resolved

lemma Resolved.reindex (h : r.Resolved A) (f : V.Reindex U) : (r.reindex f).Resolved A := h

lemma Halo.reindex (h : r.Halo A) (f : V.Reindex U) : (r.reindex f).Halo A := h

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
