module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Verse
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.LineCut
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Grip
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PenForms

/-!
# Standard dyads

* Shear a coordinate split (pivot pens), including step probes
  from stamped graphs. Give either square or rectangular reading.
* Cut a coordinate block into suffix and prefix (line cut).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix OpMat

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R] {J : Type} [Fintype J]

abbrev Run.Pen (r : Run) (M : ℕ → Type) (b : Bool) := r.kit.Pen r.C.side M b

namespace PivotPen

variable {e : J ↪ r.C.I} (z : PivotPen r.kit r.C.side M e)

def dyad : Dyad r M where
  sq := z.square
  A i := ∀ j, r.Chip i (r.C.side (e j))
  B i := ∀ j : Pivot.Other e, r.Chip i (r.C.side j.1)
  read i m := Equiv.ofBijective _ (z.bijective i m)
  left := z.square_eq
  right := z.square_diff

theorem lit_same (i m x y) :
    (z.dyad.lit i m).part.same x y ↔ z.read i m x = z.read i m y := Iff.rfl

theorem shade (i m) :
    z.dyad.shade i m = r.c.coords (r.t i) (Set.range e)ᶜ := by
  ext x y
  rw [Challenge.coords_same]
  exact Pivot.rest_eq _

variable (p : Postal r.kit M R)

theorem dyad_mat : z.dyad.mat p = z.cols p * prj (R := R) e := by
  classical
  exact z.square_cols p

theorem dyad_idem : IsIdempotentElem (z.dyad.mat p) := by
  classical
  rw [dyad_mat]
  apply idem_of_mul_mul
  rw [Matrix.mul_assoc, z.prj_cols, Matrix.mul_one]

theorem axes_lit (e : J ↪ r.C.I) (i) (m : M i) :
    (axes r.kit r.C.side e).dyad.lit i m = r.c.coords (r.t i) (Set.range e) := by
  ext x y
  simp only [lit_same, Challenge.coords_same, Set.forall_mem_range]
  exact funext_iff

end PivotPen

namespace LineCut

variable {e : J ↪ r.C.I} (c : LineCut r.kit r.C.side e)

def dyad (M : ℕ → Type) : Dyad r M where
  sq := c.square M
  A := c.High
  B := c.Other
  read i _ := Equiv.ofBijective _ (c.bijective i)
  left := c.square_eq M
  right := c.square_diff M

theorem lit_same (i) (m : M i) (x y) :
    ((c.dyad M).lit i m).part.same x y ↔ c.high i x = c.high i y := Iff.rfl

theorem dyad_block [DecidableEq J] (p : Postal r.kit M R)
    (b) (h : ∀ j, r.C.side (e j) = b) :
    (c.dyad M).mat p = box e (sc J (p.hi b c.b)) :=
  c.square_block p b h

end LineCut

namespace Bay.Story.Verse

variable {b : Bay r} {g : b.Story} {radio : b.Radio} (v : g.Verse radio)
    (s : Spool) {θ : r.Ship} (hr : b.Resident s.width θ)

include v hr

theorem cols {e : J ↪ r.C.I} (z : PivotPen r.kit r.C.side b.Mark e) :
    (g.book s θ).cpos (z.cols (g.post s)) = (radio s.width).pos θ z.dyad.lit := by
  classical
  rw [← (v.dyad s hr z.dyad (z.dyad_idem _)).1,
    (g.book s θ).cpos_split (z.prj_cols _), PivotPen.dyad_mat]

theorem axes (e : J ↪ r.C.I) :
    (g.book s θ).pos (zone e) =
      (radio s.width).pos θ (b.coords (Set.range e)) ∧
    (g.book s θ).neg (zone e) =
      (radio s.width).neg θ (b.coords (Set.range e)ᶜ) := by
  let z := PivotPen.axes (M := b.Mark) r.kit r.C.side e
  rw [show b.coords (Set.range e) = z.dyad.lit from
      funext fun _ => funext fun _ => (PivotPen.axes_lit ..).symm,
    show b.coords (Set.range e)ᶜ = z.dyad.shade from
      funext fun _ => funext fun _ => (PivotPen.shade ..).symm,
    show zone e = z.dyad.mat (g.post s) by
      unfold z
      rw [PivotPen.dyad_mat, PivotPen.axes_cols]; rfl]
  exact v.dyad s hr z.dyad (z.dyad_idem _)

theorem grip {i : r.C.I} {f : r.Pen b.Mark (r.C.side i)}
    (hf : Grips i f)
    (read : b.Scan) (hs : ∀ t m x y,
      (read t m).part.same x y ↔ f t m x = f t m y) :
    (g.book s θ).cpos ((g.post s).col _ f) = (radio s.width).pos θ read := by
  obtain ⟨z, hz⟩ := hf.form
  have : read = z.dyad.lit := by
    ext t m x y
    rw [hs, PivotPen.lit_same, hz.fibers]
  rw [this, ← v.cols s hr z, hz.cpos _ _]

end Bay.Story.Verse

theorem Grips.scan {b : Bay r} {i : r.C.I} {f : r.Pen b.Mark (r.C.side i)}
    (hf : Grips i f) :
    ∃ read : b.Scan, ∀ t m x y, (read t m).part.same x y ↔ f t m x = f t m y := by
  obtain ⟨z, hz⟩ := hf.form
  exact ⟨z.dyad.lit, fun _ _ _ _ => (z.lit_same ..).trans (hz.fibers ..)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
