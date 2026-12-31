module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit

/-!
Reader: joint issuance of Silver across turns at a lineup under the reading credentials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

abbrev Lineup.Caches (L : Lineup W R) := ∀ d, Set (Root (L.g d))

namespace Exhibit

variable {L : Lineup W R} {m} (e : Exhibit L m)

abbrev Tokens := ∀ d, (e.request d).Package
abbrev salon (b : e.Tokens) (Y : L.Caches) (d) :=
  (e.request d).salon (b d) (Y d)

def Fundable (r : Reservoir) (b : e.Tokens) : Prop :=
  ∀ d, ∃ Y, ((e.request d).salon (b d) Y).Stock r

def Typed (v : S.FanMap) {M} (A : ∀ d, Coffer (L.g d) M) : Prop :=
  ∀ p : M, ∃ i : Fin v.n, (v.mask i).carrier.Nonempty ∧
    ∃ x : e.s.I → ℤ, ∀ d, (A d).gem.pose p = e.point x d ∧
      (A d).gem.foot p = v.foot _ i

structure Emerald (D : Daylight S) (r : Reservoir) (c : Census)
    (b : e.Tokens) (Y : L.Caches) : Prop where
  stock (d) : (e.salon b Y d).Stock r
  bills {h X} : L.Trip h X → e.Bright h X →
    ∀ v : S.FanMap, v.front ⊆ e.market →
      ∃ (M : Type) (A : ∀ d, Coffer (L.g d) M)
        (s : Silverware L.seat M),
        e.Typed v A ∧
        ∀ (d : R) {f j K}, f ⊆ h → Cove (L.g d) K (L.t X d) f j →
          ((L.pack h X).pulp d).Silver D r c
            (e.salon b Y d).pantry K f j v (A d) s

omit [VelocityKit] [Serre.Available]

lemma request_flare_eq (d : R) (o : Locker.Request (L.center m d))
    (b : o.Package) (X Y) : (o.salon b X).flare = (o.salon b Y).flare := by
  cases o <;> rfl

lemma salon_flare_eq (b : e.Tokens) (Y : L.Caches) (d) (X) :
    (e.salon b Y d).flare = ((e.request d).salon (b d) X).flare :=
  request_flare_eq d _ _ _ _

end Exhibit

structure Reader (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  sent {R : Type} (L : Lineup W R) : L.Ready → ∀ {h X}, L.Trip h X → (L.pack h X).Sent
  issue {R : Type} (L : Lineup W R) : L.Ready →
    ∀ {m} (e : Exhibit L m), e.Good → ∀ b : e.Tokens, e.Fundable r b →
      ∃ Y : L.Caches, e.Emerald D r c b Y

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
