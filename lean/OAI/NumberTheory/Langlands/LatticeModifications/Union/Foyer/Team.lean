module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Calendar
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage

/-!
# Team wages

Paper 4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union
open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT
open Pad Bursary Inspector Observance LatticeModifications.Place Arith.Place
open scoped _root_.Topology Ac
attribute [local instance] Podium.minusQ
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer

section
variable {U : UFrame I} {d : Deck U} {f : Face} {q b q' b' : ℚ} {w : I → Sigils}

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available] in
private lemma switch (t : OpenYear d f q' b' w) :
    ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f q b w A z →
      Filigree.Ticket (d.epoch.inn i) f q' b' w A z := by
  filter_upwards [t.epic] with i T
  obtain ⟨A', z', T⟩ := T
  intro A z h
  obtain ⟨_, e, e'⟩ := (h.eqn.and T.eqn).exists
  have a : A = A' := by simpa using congrArg Sigils.forget (e.symm.trans e')
  exact { h with live := a.symm ▸ T.live }

end

variable {s : Foyer P I} {g : Rise P.l Unit}
  {j : ℕ} {y : ℚ} {A : I → Tokens}

/-- The annual claims of epoch employment for qualified point jobs
can be made on the same tickets as used in the Glow assay. -/
lemma Booked.hired {x n} (b : s.Booked j x A n) {q} {r : Sprig g}
    (e : Engagement (o := P.out) s.deck P.t s.G j q y (glyph s.deck A) r) :
    s.Hired j y A r := by
  constructor
  · filter_upwards [e.wages, switch (q := 1) (b := 0) e.year] with i w sw
    exact fun A z t => w A z (sw A z t)
  · intro k
    apply (e.backs k).trans
    constructor
    · intro h
      filter_upwards [h, switch (q := 1) (b := 0) e.year] with i hi sw
      exact fun A z t => hi A z (sw A z t)
    · intro h
      filter_upwards [h, switch (q := q) (b := y) b.year] with i hi sw
      exact fun A z t => hi A z (sw A z t)

variable {a : ι → District g}

omit [Serre.Available]
lemma mails (hy : 0 ≤ y)
    (h : 0 < y → ∀ i, ∃ k, (s.theatre j).Sated (a i) y A k) :
    ∃ k, s.Mails j a y A k := by
  rcases hy.eq_or_lt with eq | pos
  · exact ⟨fun _ => ⊥, fun _ _ => rfl, fun p => (p.ne eq).elim⟩
  · choose k hk using h pos
    exact ⟨k, fun e => (pos.ne' e).elim, fun _ => hk⟩

lemma Paid.fits [Fintype ι] {k} (p : s.Paid j a y A k) (hy : 0 ≤ y) :
    (s.theatre j).FitsScore A (Finset.univ.sup k) := by
  unfold Theatre.FitsScore AtOrBelow Theatre.atGlyph
  simp only [Finset.sup_apply]
  apply tended_by _ (fun _ => Terrain.unit_pos ..)
  intro i
  rcases hy.eq_or_lt with eq | pos
  · rw [p.zero eq.symm i]
    simp [gap]
  · exact (p.piece pos i).fits

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
