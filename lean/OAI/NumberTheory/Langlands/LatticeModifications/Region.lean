module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.Site

/-!
# Compact regions for Dealer coverage

The ABI here is a compact region including the pigments under consideration,
ready to call `Iris.Dealer.Coverage`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Mandate Clearance

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {D : Domain S.clock}

namespace Clearance.Domain

open Classical in
def region (D : Domain S.clock) (p : Nat.Primes) (q : S.QuakeShape) :
    Set (S.clock.Pigment → ℝ) :=
  if ∀ d, D.Strict p (q.order d) then D.Envelope else ∅

lemma Good.region_compact (g : D.Good) (p : Nat.Primes) (q : S.QuakeShape) :
    IsCompact (D.region p q) := by
  unfold region
  split
  · exact g.envelope
  · exact isCompact_empty

lemma Good.region_bold (g : D.Good) (p : Nat.Primes) (q : S.QuakeShape) :
    ∀ u ∈ D.region p q, S.clock.Bold p q.order u := by
  unfold region
  split
  · exact bold g ‹_›
  · exact fun _ h => h.elim

lemma region_eq {q : S.QuakeShape} (h : q.Ordinary) (s : D.Strict p (q.order false)) :
    D.region p q = D.Envelope := by
  apply ite_eq_left
  rintro (_|_)
  · exact s
  · rw [← h]; exact s
end Clearance.Domain

namespace Mandate.Layout.Red

variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y} {L : Layout P}

lemma envelope_left (r : L.Red D) (g : D.Good) (side : P.X → Bool) :
    S.clock.tint side (fun i => P.t.colors i) L.wx ∈ D.Envelope :=
  haveI : Nonempty P.X := ⟨P.i⟩
  r.left.envelope g (fun i => r.colors _ (P.left i.property)) side

lemma envelope_right (r : L.Red D) (g : D.Good) (side : P.Y → Bool) :
    S.clock.tint side (fun i => P.t.colors i) L.wy ∈ D.Envelope :=
  haveI : Nonempty P.Y := ⟨P.j⟩
  r.right.envelope g (fun i => r.colors _ (P.right i.property)) side

end Mandate.Layout.Red

end OAI.NumberTheory.Langlands.LatticeModifications
