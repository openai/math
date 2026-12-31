module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Turret
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement

/-!
# Tiny lift passive pulse

The outer and yearly indices are those of a Peak turret. The pulse will
transfer bare words from X into the aggregate plateau, inserting a
specified word. This file: arithmetic interface and visibility criterion,
before asserting which eligible words it works on.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Filter
open scoped Ac Topology


variable {I : Type}

/-- A passive flare to transport X words to the plateau with a certain
`extra` prefix. Widths and valuations specified separately. -/
structure Flare (M : Machine I) (R : Turret) (extra : I → Tokens) where
  D : ∀ y : R.Year I, M.N y.2
  E : ∀ y : R.Year I, M.N y.2
  p : ∀ (y : R.Year I), R.M y.1 → Mor (D y) (M.V y.2 (extra y.2) ⊗ₒ E y)

/-- Palette for high & low. Each cell given by ordinary plates in
the common year-lamp. (Spectrum formula via specialization at
constant aperture.) -/
abbrev Chromatic {M : Machine I} (L : Lamps M) (R : Turret) :=
  ∀ t : R.T, R.M t → Bool → Plate L

namespace Flare

variable {M : Machine I} {R : Turret} {extra : I → Tokens} (f : Flare M R extra)

def plug (y : R.Year I) (j : R.M y.1) (A : Tokens) :
    Mor (M.V y.2 A ⊗ₒ f.D y) (M.V y.2 (A ∪ extra y.2) ⊗ₒ f.E y) :=
  Insert.one ((M.book y.2).mul ..) (f.p y j)

variable {L : Lamps M} (P : Chromatic L R)

/-- Cut at the source by pulling all cell plate conditions back.
Uses one receipt (shared across cells). -/
def kernel (y : R.Year I) (A : Tokens) (r : Slip M y.2) (c : Bool) :
    (L y.2).Cut (M.V y.2 A ⊗ₒ f.D y) := by
  letI := Fintype.ofFinite (R.M y.1)
  exact Finset.univ.inf fun j =>
    ((L y.2).eval.map (f.plug y j A)).pull
      ((L y.2).wr ((P y.1 j c).signed y.2 _ r) (f.E y))

def shortage (y : R.Year I) (A : Tokens) (r : Slip M y.2) : ℝ :=
    (L y.2).ν (Sb.defect ⊤ (f.kernel P y A r false))
    + (L y.2).ν (Sb.defect (f.kernel P y A r true) ((L y.2).deep _))

/-- Visibility for a choice of words A: the flare plugs in every cell,
and jointly detects. I.e., intersections for hi contain top; for lo,
contained in `deep`. Measured in Fog at the specified `size`. -/
def Visible (U : UFrame I) (size : I → ℝ) (A : R.Year I → Tokens) :=
  ∀ r : (y : R.Year I) → Slip M y.2,
    (∀ᶠ y in (R.frame U).f, (r y).Valid (A y ∪ extra y.2)) →
      Tendsto (fun y => f.shortage P y (A y) (r y) / size y.2) (R.frame U).f (𝓝 0)

/-- Battery sizes. If number of satellites is S × u_year (u_year
the unit of Y marker), use this as `rate`. -/
def Scaled (U : UFrame I) (rate : I → ℝ) :=
  ∀ᶠ y in (R.frame U).f,
    (M.bench y.2).rank (f.D y) = 1 ∧ (M.bench y.2).rank (f.E y) = (rate y.2)⁻¹

end Flare

variable {M : Machine I} {R : Turret} {extra : I → Tokens}

/-- A word sampled from annual packets then stamped (at a final
marker m). Pre-stamp, it is in a common yearly locker G with room to
spare. All choices have a prescribed actual width year by year.
The locker must avoid `extra`. -/
def Locked (s : Station I) (m : I → Marker) (x : Qty)
    (avoid : I → Tokens) (A : R.Year I → Tokens) :=
  ∃ G : I → Tokens, ∃ w : I → Qty,
    Usage s.U s.K s.F (fun _ => Set.univ) G ∧
    (∀ᶠ i in s.U.f, Disjoint (G i) (avoid i)) ∧
    Approaches s.U s.F w x ∧
    ∀ᶠ y in (R.frame s.U).f,
      (m y.2).word ⊆ A y ∧ A y ⊆ (m y.2).word ∪ G y.2 ∧ (A y).width = w y.2

/-- This flare covers the strictly positive ray in station s. -/
def Flare.Covers {L : Lamps M} (f : Flare M R extra) (P : Chromatic L R)
    (s : Station I) (m : I → Marker) (H : Qty) :=
  ∀ b : ℚ, 0 < b → ∀ A,
    Locked s m (b • H) extra A → f.Visible P s.U (s.unit m) A

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
