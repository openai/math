module

public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster
public import OAI.NumberTheory.Langlands.Price.IntegralRead
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Reindex
public import OAI.NumberTheory.Langlands.Probe.Single

/-!
# Single-axis grid synthesis

Interface used in P4 §91 and §92, and P5. A plate prescribes
a finite grid with budgets, over one probe axis and dimension d.
Points represent the widths

    step * [-pad, …, top].

A light into a rational probe suggests a canonical raster over
the plate, via zeroth cohomology of evaluation on the points
(`Plate.draw`). This leads to an application of the positive
grid technology when the plate is `Ready`:

* The light should display one's price at the specified
  parameter (-1 + h i).
* Then the screen of the raster satisfies Projects at this
  price (in fact, on its whole radius-0.001 ball).

More generally one can use any specified raster together with
natural isomorphisms to these functors and transformations
(`Raster.Agrees`).

`GridAPI` asks for ready plates at small heights h, with step
arbitrarily small and for any padding. Padding beyond zero is
useful in propagation for single-corner tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.CategoryTheory Probe
open scoped Ac

variable {C : TriCat.{0}} {E : Ac.{0}}

section

variable {ι : Type} {d : ι → ℕ} {p : Panel d}

def Panel.Test.diff (t : p.Test) (k : ℕ) (j : t.Layer (k+1)) (i : t.Layer k) :
    bundle d (t.pt i).val ⟶ bundle d (t.pt j).val :=
  Cube.delta (koszul d t.x.val t.i (show 0 ≤ 1 by decide)) i.val j.val

def Raster.Agrees (r s : Raster p C E) : Prop :=
  ∃ e : ∀ x, AI (r.view x) (s.view x),
    ∀ t k j i X, (r.edge t k j i).app X ≫ₐ ((e _).app X).hom =
      ((e _).app X).hom ≫ₐ (s.edge t k j i).app X

theorem Raster.agrees_refl (r : Raster p C E) : r.Agrees r :=
  ⟨fun _ => .refl _, fun _ _ _ _ _ => by simp⟩

end

structure Plate (d pad : ℕ) where
  step : ℚ
  pos : 0 < step
  top : ℕ
  fits : d ≤ top
  budget : Budget

namespace Plate

variable {d pad : ℕ} (a : Plate d pad)

def panel : Panel (one d) where
  lo := pt (-(pad : ℤ))
  hi := pt (a.top : ℤ)
  fits i := by simpa [one] using show -(pad : ℤ) + d ≤ a.top by have := a.fits; omega

abbrev Point := a.panel.Point
abbrev format := a.panel.format a.budget

def zero : a.Point := ⟨pt 0, by simp [panel]⟩

def zoom : Zoom Unit := ⟨pt a.step, 0, fun _ => a.pos⟩

/-- Width of a point. -/
def grade (x : a.Point) : ℚ := a.zoom.ints.level x.val ()

theorem grade_eq (x : a.Point) : a.grade x = a.step * (x.val () : ℚ) := by
  rw [grade, Zoom.ints_level]
  simp [Zoom.index_apply, zoom]

@[simp] theorem grade_zero : a.grade a.zero = 0 := by simp [grade_eq, zero]

theorem grade_lower (x : a.Point) : -(pad * a.step) ≤ a.grade x := by
  rw [grade_eq, ← neg_mul, mul_comm _ a.step]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (x.property ()).1) a.pos.le

theorem grade_nonneg (a : Plate d 0) (x : a.Point) : 0 ≤ a.grade x := by
  simpa using a.grade_lower x

/-- Selected line arrows for the raster differentials. -/
def cross (t : a.panel.Test) (k : ℕ) (j : t.Layer (k+1)) (i : t.Layer k) :
    ln d (a.grade (t.pt i)) ⟶ ln d (a.grade (t.pt j)) :=
  (a.zoom.ints.line (one d)).map (t.diff k j i)

variable {A : DG.DGCat.{0}} [DG.Stable A]

/-- Observation on any rational line. -/
abbrev sight (d : ℕ) (H : AF A.triCat.ac E) (x : ℚ) :
    AF (cat ℚ (one d) A).triCat.ac E :=
  (eval_exact ℚ (one d) A (pt x)).af.seq H

abbrev sightMap (H : AF A.triCat.ac E) {x y : ℚ} (f : ln d x ⟶ ln d y) :
    AT (sight d H x) (sight d H y) where
  app X := H.map (A.triCat.packMor (((Probe.panel _ _ A).map f).app X))
  natural g := by
    refine (H.map_seq _ _).symm.trans (Eq.trans ?_ (H.map_seq _ _))
    exact congrArg (fun f => H.map (A.triCat.packMor f))
      (((Probe.panel _ _ A).map f).naturality g.untri)

/-- Canonical raster. -/
abbrev draw {F : C ⥤ (cat ℚ (one d) A).triCat}
    (h : TriCat.Exact F) (H : AF A.triCat.ac E) : Raster a.panel C E where
  view x := h.af.seq (sight d H (a.grade x))
  edge t k j i := (sightMap H (a.cross t k j i)).pre h.af

def z (h : ℚ) : ℂ := -1 + h * Complex.I

@[simp] theorem z_re (h) : (z h).re = -1 := by simp [z]
@[simp] theorem z_im (h) : (z h).im = h := by simp [z]

structure Ready (h : ℚ) : Prop where
  ok : a.format.Ok
  projects [PricingAPI] {D A : DG.DGCat.{0}} [DG.Stable D] [DG.Stable A]
    {E : Ac.{0}} [Abel E] [Measured E]
    {P : { p : Price A.triCat // p.Complete }} {H : AF A.triCat.ac E}
    (zeroth : P.val.Zeroth H)
    {Q Q' : Price D.triCat}
    {F : D.triCat ⥤ (cat ℚ (one d) A).triCat}
    (disp : Q.Display (price (one d) P (pt (z h))) F)
    (near : Q.Close Q' (1/1000))
    {r : Raster a.panel D.triCat E} (e : r.Agrees (a.draw disp.exact H)) :
    (r.screen a.budget).Projects Q'

def repad (k : ℕ) (b : Budget) : Plate d k := { a with budget := b }

def Available (d : ℕ) (h : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ a : Plate d 0, a.step ≤ ε ∧ a.Ready h ∧
      ∀ k, ∃ b, (a.repad k b).Ready h

theorem Available.get {h} (v : Available d h) : ∃ a : Plate d 0, a.Ready h :=
  let ⟨a,_,r,_⟩ := v 1 one_pos
  ⟨a,r⟩

def Available.plate {h} (v : Available d h) : Plate d 0 :=
  v.get.choose

theorem Available.ready {h} (v : Available d h) : v.plate.Ready h :=
  v.get.choose_spec

end Plate

class GridAPI : Prop where
  availability (d : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ h ∈ Set.Ioc 0 δ, Plate.Available d h

namespace Plate

variable [GridAPI]

def height (d : ℕ) : ℚ := (GridAPI.availability d).choose

theorem height_pos (d) : 0 < height d := (GridAPI.availability d).choose_spec.1

theorem available (d) {h : ℚ} (pos : 0 < h) (le : h ≤ height d) : Available d h :=
  (GridAPI.availability d).choose_spec.2 _ ⟨pos,le⟩

theorem here (d) : Available d (height d) :=
  available d (height_pos d) le_rfl

end Plate
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
