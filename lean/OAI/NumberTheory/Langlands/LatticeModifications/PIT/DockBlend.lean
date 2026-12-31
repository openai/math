module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock.DockAxis
public import OAI.NumberTheory.Langlands.LatticeModifications.Plash
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free

/-!
# Dock: rectangles and mixed products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Filter
open Supply
open scoped Topology

section
variable [Serre.Available.{0}] {B : Bench} {I : Type} {U : UFrame I} {B' : I → Bench}
  {p : Lamp B} {q : ∀ i, Lamp (B' i)}
  {L : Lens p.eye U (fun i => (q i).eye)} {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
  {x : L.Cross X X'} {y : L.Cross Y Y'}
  {A : p.Cut X} {A' : ∀ i, (q i).Cut (X' i)} {D : p.Cut Y} {D' : ∀ i, (q i).Cut (Y' i)}

/-- To match a rectangle product, require spectator matching on the left
and a matched cover on the right. -/
lemma Row.rectangle (h : Row p U q L x A A') (hp : p.Full) (hq : ∀ i, (q i).Full)
    (fp : p.Free A) (fq : ∀ᶠ i in U.f, (q i).Free (A' i))
    (k : ColumnMatch p U q L y D D') :
    (L.clasp (L.tensor x y)).Tints (p.rectangle A D)
      (fun i => (q i).rectangle (A' i) (D' i)) := by
  obtain ⟨Z, Z', z, f, g, fg, rfl, e⟩ := k
  rw [fp.rectangle_range hp.rich hp.runs.some, ← p.eye.map_wl]
  apply ((h.wr z).push (fg.wl x).clasp L.scales.exact).congr
  filter_upwards [fq, e] with i hi ei
  rw [ei, hi.rectangle_range (hq i).rich (hq i).runs.some, (q i).eye.map_wl]
end

namespace Dock

variable [Serre.Available.{0}] {I J : Type} {s : Station I} {t : Station J}
  {M : Machine I} {N : Machine J} {b : s.U.Branch t.U}
  {p : Lamps M} {q : Lamps N} {d : Dock s t b p q}
  {x y : Qty} {P Q R : Plate p} {P' Q' R' : Plate q}

/-- Match by columns on the right side of a blend. -/
def Coats (d : Dock s t b p q) (Q : Plate p) (Q' : Plate q) :=
  ∀ᶠ i in s.U.f, ∀ hi : d.good i, ∀ A : Tokens, A ⊆ (s.K i).tokens →
    A.Fits s.F → A.Plain → ColumnMatch _ _ _ _ ((d.grade i hi).v (deg A))
      (Q.cut i A) (fun j => Q'.cut j A)

def spoils (P Q R : Plate p) (i : I) (A B : Tokens) :=
  (P.product Q i A B (A ∪ B)).defect (R.cut i (A ∪ B))

lemma Safe.blend (h : d.Safe) (hp : ∀ i, (p i).Full) (hq : ∀ j, (q j).Full)
    (fp : OrdFree s x P) (fq : OrdFree t x P')
    (cp : d.Rows P P') (cq : d.Coats Q Q') (cr : d.Rows R R')
    (fee : OrdBlend t x y P' Q' R') : OrdBlend s x y P Q R := by
  intro A B m n a e f
  apply h.small a (fee _ _ _ _ (h.mark a) (h.mark e) (h.fits a e.allowed f))
  have ea : Eligible s A := ⟨a.allowed, a.plain⟩
  have eb : Eligible s B := ⟨e.allowed, e.plain⟩
  have ef : ∀ᶠ i in s.U.f, ∀ᶠ j in (b.over i).f, (q j).Free (P'.cut j (A i)) :=
    b.assemble.mp (fq _ _ (h.mark a))
  filter_upwards [h.good, h.oldLamp, b.eventually_iff.mp h.newLamp,
    fp _ _ a, ef, cp.applies ea, cq, eb.valid, eb.fits, eb.plain, cr.applies (ea.union eb)]
    with i hi old new pf qf p' q' v w z r'
  have fTint := ((p' hi).rectangle (hp i) hq pf qf (q' hi _ v w z)).push
    (pasBook (A i) (B i) (A i ∪ B i)).rel.clasp (d.lens i hi).scales.exact
  have estimate : Tendsto (fun j => (q j).ν (spoils P' Q' R' j (A i) (B i))) (b.over i).f
      (𝓝 ((p i).ν (spoils P Q R i (A i) (B i)))) :=
    Lamp.νLimit _ old new (fTint.defectLimit (r' hi).tints (d.lens i hi).scales)
  apply estimate.congr'
  filter_upwards [b.back i] with j ji
  subst i
  rfl
