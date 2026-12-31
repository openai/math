module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Peak station with padding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Filter

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

lemma mild (v : Arena S B) : Mild v.wide where
  pad := zero_le_one
  lax A B e h := by
    have c : ∀ᶠ t in v.U.f, ∀ᶠ i in v.wheel.U.f, A (t,i) ⊆ B (t,i) := (UFrame.eventually_prod _).mp e
    exact (c.and h).mono fun _ g => g.2.mono g.1
  union A B e h := by
    change ∀ᶠ t in v.U.f, RoleSpare v.wheel.U (A ∘ Prod.mk t) at e
    exact (e.and h).mono fun _ g => g.1.union g.2

lemma widen_near {x y} (h : Near v.st y x) : Near v.wide y x :=
  ⟨h.supports,h.current,h.le,
   fun c e g => (h.upper c e g).mono fun _ i =>
    i.trans (by gcongr; exact zero_le_one)⟩

lemma widen_mark {x A m} (h : Mark v.st x A m) : Mark v.wide x A m :=
  ⟨h.white,widen_near h.width,h.allowed,h.marked,h.gate,h.trim⟩

lemma widen_ord {x A m} (h : OrdMark v.st x A m) : OrdMark v.wide x A m :=
  ⟨widen_mark h.toMark,h.plain⟩

lemma widen_fits {A m Y} (h : Fits v.st A m Y) : Fits v.wide A m Y :=
  ⟨h.disj,h.before⟩

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
