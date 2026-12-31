module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Budget

/-!
# Setting up a till
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Teller Pillar Bakery Wall
open scoped Ac

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}

lemma Good.knits {s : Station I} {p : Lamps M} {h : Holders p} {σ : Type} {O : Orchard σ}
    {q : Period s h O} (g : q.Good) {D : Type} [AddCommGroup D] [Module ℚ D]
    (fee : D →+ O.Fee) (x a) : (q.reel fee).Knits s x a := by
  intro t ht Y st
  have sal : (q.panel (fee (t • a))).Sal s.U := q.booklet.pin_sal ..
  filter_upwards [sal, g.sleeve, st.steps, st.width] with i sal sl hi wi
  obtain ⟨v, b⟩ := Bought.exists_buy (g := h.gears i) sl.stock (sal (Y i))
  exact ⟨v, hi, wi, (sl.valid.rank _).symm.trans b.rank, b⟩

private lemma drop_eq {c : Studio} {X : c.N} (A B : c.g.Cut X) :
    @drop c _ A B = gap A B := (gap_eq A B).symm

private lemma drop_mon {c : Studio} {X : c.N} {A B A' B' : c.g.Cut X}
    (l : A' ≤ A) (r : B ≤ B') :
    0 ≤ @drop c _ A' B' ∧ @drop c _ A' B' ≤ @drop c _ A B := by
  rw [drop_eq, drop_eq]
  exact ⟨gap_nonneg .., (gap_mono_left l _).trans (gap_anti_right r _)⟩

namespace Till

variable {s : Station I} {v : Viewer M} {h : Holders v.lamp} {Q : Counter S s.F}
  {a : Till s v h Q}

private lemma goes_mono {A m} {P Q₁ P' Q₂ : Plate v.lamp}
    (g : a.era.annual.Goes A m P Q₁)
    (l : ∀ i, P'.cut i (A i) ≤ P.cut i (A i))
    (r : ∀ i, Q₁.cut i (A i) ≤ Q₂.cut i (A i)) :
    a.era.annual.Goes A m P' Q₂ :=
  Budget.tinyLe g (.of_forall fun i => drop_mon (l i) (r i))

namespace Opened

variable [PeriodKit] (till : a.Opened)
include till

lemma sound : a.era.Sound := PeriodKit.sound till.bank.toGood

lemma ready : a.era.annual.Ready := ⟨till.sound.valid, till.bank.sound, till.lamps⟩

lemma valid : a.salary.Valid where
  mild := till.mild
  one := till.one
  healthy := till.healthy
  align := till.paint
  tiler := till.tiler
  mix := till.mix
  ready := till.ready
  whole := till.sound.whole
  squeezed := till.squeeze

lemma post {x A m} (mark : OrdMark s x A m) : a.era.annual.Post 0 A m :=
  ⟨⟨trivial, (till.sound.whole.white mark.toMark).wide⟩, x, mark⟩

lemma live {x b} (l : Q.ledger.live x b) :
    a.O.Live (a.era.annual.ink x) (a.fee b) :=
  till.valid.live l le_rfl

lemma white {x b} (l : Q.ledger.live x b) : s.F.White x :=
  (till.valid.heading.bright l).1

variable [WageKit]

lemma high (x) : OrdLE s x ⊤ (a.salary.office.duo.hi 0) := by
  change OrdLE s x ⊤ (a.era.annual.plate 0 (a.fee 0))
  rw [map_zero]
  intro A m mark
  exact (WageKit.ledger till.ready).ble (till.sound.whole.start (till.post mark))

lemma low (x) :
    OrdLE s x (a.salary.office.duo.lo 0) (Plate.push ⊤ v.lamp.τ) := by
  change OrdLE s x (a.era.annual.lo 0 (a.fee 0)) _
  rw [map_zero]
  intro A m mark
  apply (WageKit.ledger till.ready).ble
  exact goes_mono (till.sound.whole.low (till.post mark) 0
    (till.sound.whole.white mark.toMark).valid)
    (fun _ => le_rfl) (fun _ => Mor.push_mono _ le_top)

set_option backward.isDefEq.respectTransparency.types false in
lemma shift (t) (ht : 0 < t) : Shift a.era.annual 0 (a.sun t) t where
  nonneg := ht.le
  le hp b vb := by
    have eq (P) : (a.sun t).image v P = P.push (a.era.scalar t) := by
      unfold Sun.image Plate.push
      simp only [till.acts t ht]
    rw [eq]
    exact (WageKit.ledger till.ready).ble (till.sound.mirror hp b vb t ht.le).1

  ge hp b vb := by
    have eq (P) : (a.sun t).preimage v P = P.pull (a.era.scalar t) := by
      unfold Sun.preimage Plate.pull
      simp only [till.acts t ht]
    rw [eq]
    have vb' := vb.shift till.ready.sound till.ready.window.le
    exact (WageKit.ledger till.ready).ble (goes_mono
      (till.sound.mirror hp _ vb' t ht.le).2.2 (fun _ => inf_le_right) (fun _ => le_rfl))

variable [PrintingKit] [EpisodeKit] [RaiseKit]

theorem active : a.Active := by
  have r : a.era.Reserve a.fee := till.bank.reserve
  have c : a.deposit.Capital a.reel := fun _ _ l =>
    ⟨r.native (till.white l) (till.live l), till.bank.toGood.knits _ _ _⟩
  exact ⟨⟨till.valid, (fun _ _ _ w => w.1 (Knobs.stay s)), till.shift, ⟨_, c⟩,
    (fun x _ => till.high x), (fun x _ => till.low x)⟩, c, r⟩

end Opened

theorem kit [PeriodKit] [WageKit] [PrintingKit] [EpisodeKit] [RaiseKit] : TillKit :=
  ⟨fun h => h.active⟩

end Till
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
