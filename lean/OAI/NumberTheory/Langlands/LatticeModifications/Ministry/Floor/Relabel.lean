module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bonus
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Gates

/-!
# Raw-to-provincial pricing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor
namespace Relabel

variable {U : UFrame I} {g : I → Mirror.Gear} {X : Type*} {Y : Type*}
    {B : ∀ i, (g i).N}
    {f : X → Y} {x : Register U g X B} {y : Register U g Y B}

lemma full (b : Relabel f x y) (a : Y → ℝ) (E) :
    y.Full a E ↔ x.Full (a ∘ f) E := by
  unfold Relabel at b
  subst y
  exact Epic.Crate.full_retag (p := x.crate)
    (site := fun i => f ∘ (x.crate.stall i).tag) (.of_forall fun _ _ => rfl) _

lemma value (b : Relabel f x y) (a : Y → ℝ) :
    y.crate.value a = x.crate.value (a ∘ f) := by
  unfold Relabel at b
  subst y
  exact Epic.Crate.value_retag (p := x.crate)
    (site := fun i => f ∘ (x.crate.stall i).tag) (.of_forall fun _ _ => rfl)

end Relabel

namespace Bonus
variable {Q : Floor r h e}
  (b : Q.Bonus)
  (q : Q.Paid)
  {d : Bool} {A : I → Tokens} {a : e.P.O.S → ℝ} {P : Receipt h A}
include b q

lemma relabel (z : PlainPage (wing r s d) A) :
    ∀ᶠ i in r.U.f,
      Relabel (e.P.site _) ((Q.raw d).reg Q.D.epoch A i) ((Q.uni d).reg Q.D.epoch A i) := by
  filter_upwards [z.slots] with i zi
  exact b.labels d (zi.trans (wing_slots q.slots _)) _

lemma cost (z : PlainPage (wing r s d) A) (a : e.P.O.S → ℝ) :
    (Q.uni d).cost Q.D.epoch A a =ᶠ[r.U.f]
      (Q.raw d).cost Q.D.epoch A (a ∘ e.P.site _) :=
  (b.relabel q z).mono fun _ s => s.value a

lemma charges (z : PlainPage (wing r s d) A)
    (ua : (Q.uni d).Charges Q.D.epoch A a P) :
    (Q.raw d).Charges Q.D.epoch A (a ∘ e.P.site _) P where
  small := ua.small.comp _
  full := ((b.relabel q z).and ua.full).mono fun _ ⟨e,E,f,s⟩ =>
    ⟨E,(e.full _ _).mp f,s⟩

end Bonus
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
