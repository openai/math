module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daybreak

/-!
# Movement of Bare between patches: primitive criteria

* Ignition is purely coefficient arithmetic. In addition to stable
  transfer, asks the replicated-button property and access to all
  auxiliaries (for recognizing the arrow by raw sails).
* Goes is for a patch pair. Asks arithmetic passage and convertible scales.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Supply Travel Filter
open scoped Ac

variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {K : Ac.{0}} [Tensor K] {x : Years K S} {y : Years K T}

def Year.Wide {R : Script} (x : Year K R) : Prop :=
  ∀ a : x.bench.N, ∃ w, x.rank w = x.bench.rank a

variable [Serre.Available.{0}] {b : U.Branch V}

namespace Shift

structure Ignited (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) : Prop where
  stable : k.Stable
  replicate : ∀ᶠ i in U.f, (k.coil i).day.Replicates (p i) q
  wide : ∀ᶠ i in U.f, (x i).Wide

structure Goes (k : Shift x b y) (A : S.Patch) (B : T.Patch) (F : Face)
    (a : Face → ℝ) : Prop where
  passage {d : Deck U} : d.Under F → k.cable.Passage b d A B
  rate {d : Deck U} : d.Under F → ∀ {e : Deck V}, e.Under F → d.Sync b.base e →
    ∀ {m n}, A.OK d m → B.OK e n →
    ∀ {g : Face}, g.Nonempty → d.Covers g →
      m.Rate b.reindex n g (a g)

variable {k : Shift x b y} {A : S.Patch} {B : T.Patch} {F : Face} {a : Face → ℝ}

lemma Goes.sub (h : k.Goes A B F a) {G : Face} (le : G ⊆ F) : k.Goes A B G a where
  passage d := h.passage (d.mono le)
  rate d _ e := h.rate (d.mono le) (e.mono le)

lemma Goes.of_fuel {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {s : I → Schedule c} {t : J → Schedule c} {q : Fuel} {p : ℕ → ℝ}
    (hs : A.Fueled U q s) (ht : B.Fueled V q t)
    (quo : Schedule.Quotients s b.reindex t F p)
    (pas : ∀ d : Deck U, d.Under F → k.cable.Passage b d A B) :
    k.Goes A B F (fun g => ∏ i ∈ g.slots, p i) where
  passage h := pas _ h
  rate {_} vd _ ve sy _ _ m n _ _ cover :=
    hs.rate ht (quo.sub (vd.covered cover)) ve.valid
      (.of_forall fun j => (sy.tray j).subset)
      ⟨vd.valid,vd.nonempty,cover,m.tray⟩ m n

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
