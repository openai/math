module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Grant

/-!
# Vanishing criteria on an ordinary word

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

variable (s : Foyer P I) [Fintype ι] {g : Rise P.l Unit}
  {C : Census} (j : ℕ) {a : ι → District g} (y : ℚ)
  (A : I → Tokens) (n : I → Marker) {d : ℝ}

/-- Matches at this aperture, on this marker. -/
def Close (q r : s.opening d) : Prop :=
  Tendsto (fun i =>
    rdist (q i (A i)) (r i (A i)) / s.station.unit n i) s.U.f (𝓝 0)

abbrev DecodesAt (q : s.opening d) (v : s.Fog d) (ε : ℝ) (i : I) : Prop :=
  Deciphers s.wa d _ (v i (s.letters A i))
    ((s.bill A d i).pull (q i (A i))) (s.station.unit n i) ε

/-- Light assay. At each tolerance, for arbitrarily high depth
cutoff: for most epochs, at *some* depth past the cutoff,
on *some* ticket and unit viewport, match the incurred displacement
and pass decipherment through that epoch. -/
def Sparse (u : Program C a) (q : s.opening d) : Prop :=
  let h := (Cloud.normalize d : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ M,
    ∀ᶠ i in s.U.f, ∃ m ≥ M, ∃ B z,
      Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0 (glyph s.deck A) B z ∧
      let t := stayDose (o := P.out) s.deck P.t i B z
      ∃ H : t.cap.Valid t.U, ∃ r : Viewport t.U, (∀ k, r.width k = 1) ∧
      ∃ v : s.Fog d, ∃ V,
        (t.cap.sound r).Shows (expandAt t r h v) V ∧
        dist V ((jointFee j y (fun l => (u l).P) (fun l => (u l).gal) t H r m).film h) ≤ ε ∧
        ∀ᶠ k in (s.deck.epoch.inn i).f, s.DecodesAt A n q v ε k

variable (C a)

/-- Primary assay. -/
def Authentic (q : s.opening d) : Prop :=
  ∃ u : Program C a, ∃ v, s.glow j y A u v ∧ s.Decoded A n v q

structure Primary (d : ℝ) : Prop where
  exists_authentic : ∃ q : s.opening d, s.Authentic C j a y A n q
  close_iff {p q : s.opening d} :
    s.Authentic C j a y A n q →
      (s.Close A n p q ↔ s.Authentic C j a y A n p)
  decodes {q : s.opening d} :
    s.Authentic C j a y A n q →
      ∀ {u : Program C a} {v}, s.glow j y A u v → s.Decoded A n v q
  quotes_iff {k} (q : s.opening d) :
    s.Mails j a y A k →
      (s.QuotesAt A n (fun _ => d) (Finset.univ.sup k) q ↔ s.Authentic C j a y A n q)
  top : y = 0 → s.Authentic C j a y A n (⊤ : s.opening d)

structure Criteria (d : ℝ) : Prop extends s.Primary C j a y A n d where
  sparse_iff : 0 < y → ∀ (u : Program C a) (q : s.opening d),
    s.Sparse j y A n u q ↔ s.Authentic C j a y A n q

end Foyer

def Recognition (W : Palace S) (D : Daylight S) (r : Reservoir) (C : Census) : Prop :=
  ∀ {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
    {g : Rise P.l Unit} {j} {a : ι → District g} {y x A n},
    s.Story D r C j a y x A n → ∀ d, 0 < d → s.Criteria C j a y A n d

end OAI.NumberTheory.Langlands.LatticeModifications.Union
