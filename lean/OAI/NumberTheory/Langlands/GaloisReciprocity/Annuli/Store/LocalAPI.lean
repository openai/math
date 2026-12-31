module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport.Control
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

/-!
# Supplying the annular estimates

Interface for the deep turning and grading calculation. The assembly through
pressure assumes no period, digit or entropy theory directly; only the properties
declared here. Compare Paper 8 F5 and F8.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store

open ArithmeticGeometry.Langlands

open Transport

/-- Price grid indexed bi-infinitely; in particular independent of final field. -/
structure Shelf where
  price : ℤ → ℝ
  strict : StrictMono price
  pos : ∀ j, 0 < price j
  rational : ∀ j, Sweep.RatDepth (price j)
  small : ∀ x : ℝ, 0 < x → ∃ j, price j ≤ x
  large : ∀ x : ℝ, ∃ j, x ≤ price j

def Shelf.delta (s : Shelf) (j) := s.price (j+1) - s.price j

/-- A finite uniform-precision test. -/
structure Gauge (p : ℕ) [Fact p.Prime] where
  samples : Tests p
  accuracy : ℝ

variable {p : ℕ} [Fact p.Prime]

abbrev Subst (p : ℕ) [Fact p.Prime] := F p →+* F p

def Gauge.Near (d : Gauge p) (j j' : Subst p) : Prop :=
  ∀ x ∈ d.samples, Deep p (j x.val - j' x.val) d.accuracy

structure Chart (p : ℕ) [Fact p.Prime] where
  dom : Set (BLine (F p))
  mv : F p → Subst p

namespace Chart

variable (ch : Chart p)

def In (z : F p) : Prop := BLine.pt z ∈ ch.dom

/-- Good chart for low and high tests. -/
structure Good (low high : Gauge p) : Prop where
  isOpen : IsOpen ch.dom
  moves : ∀ z, ch.In z → IsMove (ch.mv z)
  near : ∀ z, ch.In z → low.Near (ch.mv z) (RingHom.id _)
  poly : ∀ x ∈ high.samples,
    ∃ Q : Polynomial (F p), ∀ z, ch.In z → Deep p (ch.mv z x.val - Q.eval z) high.accuracy

/-- Pair certified at a root. -/
structure AtRoot (c : ℝ) (low high : Gauge p) (g : Gp p) (z : F p) : Prop where
  mem : ch.In z
  cut : g ∈ cut p c
  shallow : low.Near (Tilt.galois g) (RingHom.id _)
  match_high : high.Near (ch.mv z) (Tilt.galois g)

/-- Untilting defect test. -/
def Contact (z : F p) (t : ℝ) : Prop :=
  Deep p ((ch.mv z (Tilt.pFlat p)).sharp - p) t

end Chart

/-- Annular data. -/
structure Booth (p : ℕ) [Fact p.Prime] (X : Type) where
  passive : ℤ → F p → X
  gram : Gram
  plate : Gp p → ℝ → ℝ → ℝ → X
  wallet : ℤ → ℝ

namespace Booth

variable {X : Type} [Dist X] [Zero X] (t : Booth p X)

def start (j : ℤ) {I : Type} (z : I → F p) : Option I → X
  | none => 0
  | some i => t.passive j (z i)

def finish (y : ℝ) {I : Type} (g : I → Gp p) : Option I → X
  | none => 0
  | some i => t.plate (g i) 0 0 y

structure Valid (ch : Chart p) (c : ℝ) (low high : Gauge p) (D : ℝ)
    (s : Shelf) (σ : ℝ) (raw : Gp p → ℝ → X) (S : Finset (QpBar p))
    (C η cost : ℝ) : Prop where
  origin : ∀ g, t.plate g 0 0 0 = 0
  common : ∀ g g' p, t.plate g p 0 0 = t.plate g' p 0 0
  metric : ∀ g p r y p' r' y', 0 ≤ y → 0 ≤ y' →
    dist (t.plate g p r y) (t.plate g p' r' y') ^ 2 =
      t.gram.eval (p - p') (r - r') (y - y')
  raw_eq : ∀ g r, 0 ≤ r → t.plate g 0 r 0 = raw g r
  bundle : ∀ g g', (∀ a ∈ S, g a = g' a) → t.plate g = t.plate g'
  rr : t.gram.rr = 1
  close : t.gram.eval 1 1 (-1) ≤ η^2
  pp_le : t.gram.pp ≤ C
  yy_le : t.gram.yy ≤ C
  grading (j) {I : Type} [Fintype I] (g : I → Gp p) (z : I → F p)
      (h : ∀ i, ch.AtRoot c low high (g i) (z i)) :
    ∃ b, Toward (t.start j z) b ∧ Toward b (t.finish (s.price j * σ) g)
  capped : ∀ j z, ch.In z →
    dist (t.passive j z) 0 ^ 2 / σ^2 ≤ s.price j ^ 2 * C
  agreement : ∀ j z w, ch.In z → ch.In w → high.Near (ch.mv z) (ch.mv w) →
    t.passive j z = t.passive j w
  discount : ∀ j z, ch.In z → ch.Contact z (min D (s.price j - 1)) →
    dist (t.passive j z) (t.passive (j+1) z) ^ 2 / σ^2 / (2 * s.delta j) ≤
      s.delta j * t.gram.yy / 2 + (t.wallet j - t.wallet (j+1))
  budget : ∀ j, t.wallet j ∈ Set.Icc 0 cost

end Booth

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Supply of booths for all good charts. -/
def Stocks (ok : Venue p → Prop) (f : Frame p d L)
    (c : ℝ) (low : Gauge p) (B : ℕ) (S : Finset (QpBar p))
    (η cost : ℝ) (M : ℕ) (s : Shelf) (C : ℝ) (high : Gauge p) (D : ℝ) : Prop :=
  ∀ (ch : Chart p), ch.Good low high →
  ∀ (u : Post d L), Isometry u →
  ∀ V, ok V →
  ∀ σ, 0 < σ →
    ∃ t : Booth p (Fixture V d L B M),
      t.Valid ch c low high D s σ (f.raw V u B M) S C η cost ∧
      (∀ j, ∀ x ∈ ch.dom, V.admits x (t.passive j))

/-- Main interface to the deep calculation. Note low tests and root subgroup
are fixed before the tape word length and tolerances; pricing data can depend
on replica count. Nothing except booth data itself can depend on venue, scale,
or repacking of tape by u. -/
def Works (ok : Venue p → Prop) (f : Frame p d L) (k : ℕ) (sharp : Bool) : Prop :=
  ∃ c low, ∀ B, 0 < B →
    ∃ S, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∀ᶠ M in atTop, ∃ s C high D,
        Stocks ok f c low B S η (Probe.rate k sharp / (2 * Real.log p) + ε)
          M s C high D

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store
