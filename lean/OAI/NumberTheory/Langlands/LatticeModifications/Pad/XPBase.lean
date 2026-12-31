module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Account

/-!
# Reading the horizontal wage at broad tests

Statements for Era interpretation at Exchange.
This file also gives a debt criterion: the bill pins a unique cut up to agreement, if any.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

namespace LatticeModifications.Pad

open ArithmeticIntersections Arith Supply KH Filter PIT
open Solo Solo.Pulp Inspector Bursary Moray Wall Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Reamp.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {W : Palace S}
    {I : Type} {U : UFrame I}
    {D : Daylight S} {r : Reservoir} {c : Census}

variable (P : Pulp W) (m : (P.seat.script.theme I).Records)

abbrev lamps := (P.seat.years I).lamp m

/-- Candidate readings on that ordinary word. -/
abbrev Candidates (A : I → Tokens) :=
  ∀ i, (lamps P m i).Cut (((P.seat.years I).machine m).V i (A i))

abbrev SeatScores := EchoScore S I P.seat.sys
abbrev visit (K : SeatScores P (I := I)) : EchoScore S I P.out.sys :=
  fun i w => P.turn (K i w)

abbrev bill (A : I → Tokens) (i : I) :=
  changeBill P.seat.tailor () W.shop (m i) (A i)

def Pins (U : UFrame I) (f : Face) (A : I → Tokens) (n : I → Marker)
    (K : SeatScores P (I := I)) (b : Candidates P m A) : Prop :=
  Tendsto (fun i =>
    rdist ((bill P m A i).pull (b i))
      (voucher P.seat.tailor () W.foundry _ (K i (word (m i) (A i))))
    / (m.station U f).unit n i) U.f (𝓝 0)

abbrev regular (f : Face) (o : P.seat.Opals) (q z : ℚ) : Plate (lamps P m) :=
  ((P.seat.lights o I).duo f q m).hi z

variable {P m} {g : Rise P.l Unit}

/-- Wage-independent horizontal criterion. At zero, impose no
condition (take zero equations). -/
def Saturated (d : Deck U) (j : ℕ) (a : District g) (z : ℚ)
    (A : I → Tokens) (K : SeatScores P (I := I)) : Prop :=
  (z = 0 → K = ⊥) ∧
  (0 < z → StampSat (o := P.out) d P.t j a z _ (fun i => visit P K i (glyph d A i)))

structure WidePaid (p : P.Pier D r c)
    (d : Deck U) (f : Face) (j : ℕ) (a : District g)
    (x : Qty) (z : ℚ) (A : I → Tokens) (n : I → Marker) (Q : Plate (lamps P m)) : Prop where
  issue : ∃ K, Saturated d j a z A K
  criterion K : Saturated d j a z A K → ∀ b,
    Pins P m U f A n K b ↔
    EvenBle (m.station U f) (lamps P m) n b (fun i => Q.cut i (A i))
  unit : ∀ᶠ i in U.f,
    (m.station U f).unit n i = P.vol *
      ((W.bg.fuel S).ribbon (glyph d A i) * P.t.unit W.bg.gears (glyph d A i))
  medal (w) : 1 ≤ w → (P.marquis p d m f j w).Medal x A n
  earned K : Saturated d j a z A K → 0 < z → ∀ w, 1 ≤ w →
    (P.marquis p d m f j w).EchoEarned a z A (visit P K)

variable {f : Face} {A : I → Tokens} {n : I → Marker}
    {K : SeatScores P (I := I)}

/-! ### Pinning identifies up to agreement -/

section
omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp] [VelocityKit] [Serre.Available]

lemma gap_pull_epic {C : Ac.{0}} [Abel C] [Measured C] {X Y : C} {f : Mor X Y}
    (h : f.Epic) (u v : Sb Y) : gap (f.pull u) (f.pull v) = gap u v := by
  rw [← f.gap_gc, h.push_pull]

lemma pinning_test {X : I → Type} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]
    (L : Filter I) (m : I → ℝ) (pos : ∀ i, 0 < m i) (a b k : ∀ i, X i)
    (h : Tendsto (fun i => rdist (b i) (k i) / m i) L (𝓝 0)) :
    Tendsto (fun i => rdist (a i) (k i) / m i) L (𝓝 0) ↔
    Tendsto (fun i => gap (a i) (b i) / m i) L (𝓝 0) ∧
    Tendsto (fun i => gap (b i) (a i) / m i) L (𝓝 0) := by
  constructor
  · intro g
    have u := g.add h
    rw [zero_add] at u
    have est i : rdist (a i) (b i) ≤ rdist (a i) (k i) + rdist (b i) (k i) := by
      rw [rdist_comm (b i)]
      exact rdist_triangle ..
    constructor
    · apply squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (pos i).le) _ u
      intro i
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (gap_nonneg ..)).trans
        (est i)) (pos i).le
    · apply squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (pos i).le) _ u
      intro i
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left (gap_nonneg ..)).trans
        (est i)) (pos i).le
  · rintro ⟨h₁, h₂⟩
    have u := (h₁.add h₂).add h
    rw [zero_add, zero_add] at u
    apply squeeze_zero (fun i => div_nonneg (rdist_nonneg ..) (pos i).le) _ u
    intro i
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (rdist_triangle ..) (pos i).le

end

omit [VelocityKit] [Serre.Available] in
lemma Pins.iff (b : Candidates P m A)
    (epic : ∀ᶠ i in U.f, (bill P m A i).Epic)
    (h : Pins P m U f A n K b) (a : Candidates P m A) :
    Pins P m U f A n K a ↔
    EvenBle (m.station U f) (lamps P m) n a b := by
  have e (u v : Candidates P m A) :
      Tendsto (fun i => gap ((bill P m A i).pull (u i)) ((bill P m A i).pull (v i))
          / (m.station U f).unit n i) U.f (𝓝 0) ↔
      Ble (m.station U f) (lamps P m) n u v := by
    apply tendsto_congr'
    filter_upwards [epic] with i h
    apply congrArg (· / _)
    erw [gap_pull_epic h]
    exact ((P.seat.tailor.actor W.shop).gap_cost () _ _).symm
  exact (pinning_test _ _ (fun i => Scale.unit_pos ..) _ _ _ h).trans
    (and_congr (e a b) (e b a))

omit [VelocityKit] [Serre.Available] in
lemma epic {x : Qty}
    {o : P.seat.Opals} {q : ℚ} (wallet : Wallet P U m f o q)
    (h : Broad (m.station U f) x A n) :
    ∀ᶠ i in U.f, (bill P m A i).Epic := by
  filter_upwards [wallet.sound, h.allowed.valid, h.plain] with i s v l
  exact (wallet.capital.validate () s v l).1

/-! ### Prelude to bumping -/

omit [Reamp] [Serre.Available]

lemma syncRealize :
    Sync (m.station U f) ((P.realize m).station U f) :=
  ⟨rfl, rfl, rfl, rfl, rfl, .rfl⟩

lemma Frame.realize {x : Qty} {E : I → Tokens}
    (b : Frame (m.station U f) x A E n) :
    Frame ((P.realize m).station U f) x A E n :=
  syncRealize.frame b

lemma Frame.unit {x : Qty} {E : I → Tokens}
    (b : Frame (m.station U f) x A E n)
    (ok : P.Viable) {d : Deck U} (h : P.RankDeck f d m) {j} (s : f.slots = {j}) :
    ∀ᶠ i in U.f, (m.station U f).unit n i =
      P.vol * ((P.realize m).station U f).unit n i :=
  h.unit_realize ok.toFits s b.strict

end LatticeModifications.Pad
end
end OAI.NumberTheory.Langlands
