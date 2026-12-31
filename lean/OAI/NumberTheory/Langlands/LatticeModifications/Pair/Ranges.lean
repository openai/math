module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench

/-!
# Width ranges for illumination

Additional reading support for P4 pairing. The positive-price grids described
(after Definition Positive test grid) can be used in every viewing scope of
an Era album (through `Perspective.fits`). They have cells at every step and
end boxes of d+1, and we're free to pick *any* of:

* ray (rational interior direction), scale (positive rational)
* center and height (real interior, height small compared with available width)
* mesh (rational endpoints & step, step small compared with height)

Above the locally uniform scope threshold, with endpoints and spacing as
below; both smallness ratios depend only on the pencil dimension.

`Range` is not a requirement: this is a sufficient condition for producing
eligible grids. Gallery readings and results are about *any* eligible grids
(moreover, more general fitting bands, even booths not built this way).

See also Situation pair:paths, interior-ray range.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Illum Supply PIT Lab

/-- Mesh widths from left `a` to right `a + n * s`. Center-price scalars c,H.
For definiteness use a single factor K in both smallness conditions. -/
structure Range (K : ℝ) where
  a : ℚ
  s : ℚ
  pos : 0 < s
  n : ℕ
  c : ℝ
  H : ℝ
  high : 0 < H
  left : K * H ≤ c - a
  right : K * H ≤ (a : ℝ) + n * s - c
  mesh : K * s ≤ H

namespace Range

variable {K : ℝ} (r : Range K) {d : ℕ}

structure Boxes (r : Range K) (d : ℕ) : Prop where
  le : d ≤ r.n
  left : (r.a : ℝ) + d * r.s < r.c
  right : r.c < (r.a : ℝ) + ((r.n : ℝ)-d) * r.s

def z {ι : Type} (w : ι → ℚ) : ι → ℂ :=
  rc ((-r.c) • qr w) + Lab.ic (r.H • qr w)

/-- Plate shared across all ray data. For every station we may run the
*same grid format*, including budgets, box choices and test indices. -/
def Organizes (k : ℕ) (p : Plate d 0) : Prop :=
  p.top = r.n ∧
    ∀ {I : Type} [Serre.Available.{0}] {U : UFrame I}
      {f : Starlight} {F : Face} {m : f.records I}
      {O : Objective (f.years I) U F m} {σ : O.Scope} {v : Qty} {b : O.D},
      Routes O d → σ.Open → O.venue.P.Bench k →
      F.supports v → O.head.pos v b →
      σ.Allows (r.a • v) (r.a • b) →
      r.z (O.head.label v b) ∈ O.L.tube ∧
      ∃ t : Beamlet O d,
        t.SafeOn σ p ∧ t.Eligible p (O.venue.P.price (r.z (O.head.label v b))) ∧
          (∀ x, t.w (p.grade x) = (r.a + x.val () * r.s) • v) ∧
          (∀ x, t.fee (p.grade x) = (r.a + x.val () * r.s) • b)

end Range


/-- Grid format coverage and threshold coverage. -/
structure Ranges : Prop where
  grids (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, ∀ r : Range K,
    r.Boxes d ∧ ∃ p : Plate d 0, r.Organizes k p
  threshold {I : Type} [Serre.Available.{0}] {U : UFrame I}
    {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {σ : O.Scope} {d : ℕ}
    (rt : Routes O d) (h : σ.Open) {S : Set (O.ι → ℝ)}
    (cpt : IsCompact S) (pos : ∀ l ∈ S, O.L.Pos l) :
    ∃ T : ℝ, ∀ (v : Qty) (b : O.D), F.supports v → qr (O.head.label v b) ∈ S →
      ∀ a : ℚ, T < (a : ℝ) → σ.Allows (a • v) (a • b)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
