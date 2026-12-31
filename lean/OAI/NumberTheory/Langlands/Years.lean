module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks

/-! Inner checks disintegrate at the *same* epoch across a left burst. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Valid
variable {I : Type} {U : UFrame I} {J : I → Type} (V : ∀ i, UFrame (J i)) {d : Deck U}

lemma left_epoch (v : d.Valid) (n : d.Nonempty) :
    (d.left V).epoch = d.epoch.left V := by
  have s := v.sync_left V
  have a : d.first.play (U.leftPlayback V) ∈ d.left V :=
    (mem_play ..).mpr ⟨_,v.first_mem n,rfl⟩
  have b := s.right.first_mem (s.toTune.nonempty_iff.mp n)
  have e := s.right.names a b (s.first n).name
  unfold Deck.epoch
  rw [← e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Valid

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {x : Rise l y I}
variable {f : Face} {d : Deck U} {e : Bool} {n : x.Pages m}


lemma PageOK.years (b : x.PageOK m e d n) (h : x.Area f d) :
    ∀ᶠ i in U.f, Agenda.Checks (x.book m e).agenda (x.burst (d.epoch.inn i))
      (fun j => (d.tray j.1).sigils) n.plan := by
  have hb := b.ok.checks _ Finset.Subset.rfl h.burst.nonempty
  rw [h.valid.left_epoch (x.cabin.constV I) h.nonempty] at hb
  filter_upwards [U.eventually_bind.mp hb] with i hi
  obtain ⟨_,hi⟩ := hi.exists
  simp only [UFrame.Epoch.left_inn,← h.tray] at hi
  exact hi

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
