module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist.Catwalk
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Canonical

/-!
# Pair with gauges on just one side

Stylist on the other side with trivial gauges gives the canonical pose,
so e.g. quote hypotheses on the original booth there work.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {v : Venue.{0} d r} {s : Pocketlet T r}
variable {ι : Type} {n : ι → ℕ} {p : Panel n}
variable (m : Mosaic v.hall p)

abbrev classic : Design m where
  wire i := v.hall.wire (m.tile i)
  twist _ := .refl _
  edge := m.printArrow

lemma classic_square : Square (classic m) := by
  intro _ _ _ _
  change aid _ ≫ₐ _ = _ ≫ₐ aid _
  rw [Mor.aid_seq, Mor.seq_aid]

variable {m} (hr : Room (classic m) s)

lemma classic_bundle {I : Type} [Finite I] (f : I → p.Point) :
    (mint hr).sumTwist f = .refl _ := by
  apply IsoA.ext
  apply (F.biproIso ((classic m).wire ∘ f)).hom_isIso.cancel_right.mp
  refine bipro.ext_in fun i => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, F.biproIso_hom_proj]
  exact ((mint hr).proj f i).trans (by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    rw [Mor.aid_seq, Mor.seq_aid]
    rfl)

theorem style_classic [Finite ι] (b : Budget) (P : Price v.cat) :
    style hr b P = Pose.canonical (v := v.batch) (m.booth b P) := by
  let y := Pose.canonical (v := v.batch) (m.booth b P)
  exact congrArg
    (fun t => { y with slot := fun i => { y.slot i with twist := t i } })
    (funext fun i => classic_bundle hr (Panel.entry b i))

/-- For the one-sided Refit. -/
theorem classic_compare [Finite ι] (b : Budget) (P : Price v.cat) :
    (style hr b P).compare = (m.booth b P).station.compare := by
  have h : HEq (style hr b P).compare
      (Pose.canonical (v := v.batch) (m.booth b P)).compare := by
    rw [style_classic]
  exact (eq_of_heq h).trans (Pose.canonical_compare (v := v.batch) (m.booth b P))

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist
