module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom

/-!
# Good gears
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open _root_.Topology Filter

lemma Site.Good.drive (h : P.Good) : ∀ᶠ w in 𝓝 P.s.w, (P.drive w).Good := by
  have n : ∀ᶠ w in 𝓝 P.s.w, S.clock.Native p (P.s.q.shape.order false) w :=
    h.sane.native.has_room
  have s : ∀ᶠ w in 𝓝 P.s.w, S.clock.Spans p (P.s.q.shape.order false) P.hub w :=
    h.spans.has_room
  filter_upwards [n,s] with w nw sw
  exact ⟨h.panels,h.dim,⟨h.sane.diff,h.sane.ordinary,nw⟩,h.left,h.right,
    ⟨h.stays.x,h.stays.y⟩,h.fits,h.hub,sw⟩

lemma Site.Good.drive_rat (h : P.Good) : ∀ᶠ w in 𝓝 P.s.w,
    (P.drive w).s.Rational → (P.drive w).Good := by
  filter_upwards [h.drive] with w hw
  exact fun _ => hw

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
