module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate

/-!
# Nori systems over the algebraic numbers

These are comparison systems with gauge action. On cell cohomology in frames,
`Cell.Frames.nsys` records the actual comparison and gauge matrices. `IsNoriSys`
is the generated predicate.

This is a definition by realization categories; comparison with the
stable pair diagram category is a separate theorem.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

abbrev qbarMap : qbar →+* ℂ := algebraMap qbar ℂ

abbrev NSys := RSys qbar (Gauge qbarMap)

variable {X : Cell (SchFT qbar)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

/-- Forget comparison. -/
def NSys.betti (Y : NSys n) : GSys qbarMap n where
  P := 1
  T := Y.T

def _root_.OAI.NumberTheory.Transcendence.Cell.Frames.nsys (r : X.Frames qbarMap i n) : NSys n where
  P := r.period
  T := (X.gsys qbarMap i r.b).T

def NSys.cells : RSys.Pred qbar (Gauge qbarMap) :=
  fun {n} _ _ Y =>
    ∃ (X : Cell (SchFT qbar)) (i : ℤ) (r : X.Frames qbarMap i n), r.nsys = Y

abbrev IsNoriSys : RSys.Pred qbar (Gauge qbarMap) := NSys.cells.Generate

lemma tensorClosed_isNoriSys : IsNoriSys.TensorClosed :=
  NSys.cells.tensorClosed_generate


def nTate : NSys Unit where
  P := hTate.P
  T := (GSys.tate qbarMap).T

lemma betti_nTate : nTate.betti = GSys.tate qbarMap :=
  RSys.ext (map_one glDual).symm rfl

/-- The comparison jumps of cells come from gauges. -/
class NGaugeJumps : Prop where
  exists_gauge (σ : GalC) (hσ : Fixes σ qbar) :
    ∃ g : Gauge qbarMap, ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      {X : Cell (SchFT qbar)} {i : ℤ} (r : X.Frames qbarMap i n),
      r.nsys.T g = r.nsys.jump σ

/-- Realizing the Tate system. -/
class NTateTheory : Prop where
  exists_frame :
    ∃ r : (Cell.single (Gm qbar)).Frames qbarMap 1 Unit, r.nsys.dual = nTate

end OAI.NumberTheory.Transcendence.MixedTate

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open MixedTate Groups

variable {X : Cell (SchFT qbar)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
variable (r : X.Frames qbarMap i n)

lemma nsys_P : r.nsys.P = r.period := rfl

lemma nsys_T (g : Gauge qbarMap) : r.nsys.T g = g.gl X i r.b := rfl

lemma betti_nsys : r.nsys.betti = X.gsys qbarMap i r.b := rfl

lemma cells_nsys : NSys.cells r.nsys := ⟨_,_,_,rfl⟩

lemma isNoriSys_nsys : IsNoriSys r.nsys := .of r.cells_nsys

end OAI.NumberTheory.Transcendence.Cell.Frames


namespace OAI.NumberTheory.Transcendence.MixedTate

lemma isNoriSys_nTate [NTateTheory] : IsNoriSys nTate := by
  obtain ⟨r,h⟩ := NTateTheory.exists_frame
  rw [← h]
  exact .dual r.isNoriSys_nsys

end OAI.NumberTheory.Transcendence.MixedTate
