module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Shape
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkPt
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmBetti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

/-!
# The multiplicative group marked at finitely many points

We allow marks that are not distinct for more general use (in which
case relative cohomology is meant in the mapping fiber sense).

Also fix the paths on which we'll evaluate singular cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SFT Betti Cell

variable {k ι : Type} [Field k]

def sections (marks : ι → kˣ) (i : Option ι) : base (Sp k) ⟶ Gm k :=
  Gm.sectionOf (i.elim 1 marks)

variable [Finite ι]

def includeMarks (marks : ι → kˣ) : markObj (Sp k) (Option ι) ⟶ Gm k :=
  markMap (sections marks)

abbrev cell (marks : ι → kˣ) : Cell (SchFT k) :=
  Cell.pair (includeMarks marks)

/-- A choice of logarithm at each mark. -/
structure Choice (s : k →+* ℂ) (marks : ι → kˣ) where
  logs : ι → ℂ
  exp_logs (i) : Complex.exp (logs i) = s (marks i)

namespace Choice
variable {s : k →+* ℂ} {marks : ι → kˣ}

variable (s marks) in
abbrev incl := (includeMarks marks).an (Sp.pt s)

variable (s ι) in
abbrev label := markPt (Sp.pt s) (Option ι)

variable (s marks) in
abbrev pt (i) := incl s marks (label ι s i)

lemma coord_pt (i) :
    (Gm.ptEquiv (Sp.pt s) (pt s marks i) : ℂ) = s (i.elim 1 marks : kˣ) := by
  change (Gm.ptEquiv (Sp.pt s)
    ((markMap (sections marks)).pt (markPt (Sp.pt s) (Option ι) i)) : ℂ) = _
  simp [sections]

lemma coord_pt_none :
    (Gm.ptEquiv (Sp.pt s) (pt s marks none) : ℂ) = 1 := by simp [coord_pt]

variable (L : Choice s marks)

omit [Finite ι] in
lemma exp_row (i) :
    Complex.exp (row L.logs i) = s (i.elim 1 marks : kˣ) := by
  cases i <;> simp [row, L.exp_logs]

/-- The positive loop, and the specific paths from 1 to the marks. -/
def path (i) : Path (pt s marks none) (pt s marks i) :=
  let e := Gm.anHomeomorph (Sp.pt s)
  let p := ofLog (e (pt s marks none)) (e (pt s marks i)) (row L.logs i) (by
    unfold e
    rw [Gm.anHomeomorph_apply, Gm.anHomeomorph_apply, coord_pt_none, div_one, coord_pt, exp_row])
  (p.map e.symm.continuous).cast (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm

lemma coord_path (i) (t) :
    (Gm.ptEquiv (Sp.pt s) (L.path i t) : ℂ) =
      Complex.exp (row L.logs i * (t : ℝ)) := by
  let e := Gm.anHomeomorph (Sp.pt s)
  let p := ofLog (e (pt s marks none)) (e (pt s marks i)) (row L.logs i) (by
    unfold e
    rw [Gm.anHomeomorph_apply, Gm.anHomeomorph_apply, coord_pt_none, div_one, coord_pt, exp_row])
  change (e (L.path i t)).val = _
  have ht : e (L.path i t) = p t := e.apply_symm_apply (p t)
  have hn : (e (pt s marks none)).val = 1 := coord_pt_none
  exact (congrArg Units.val ht).trans (show (p t).val = _ from by
    change (e (pt s marks none)).val * Complex.exp (row L.logs i * (t : ℝ)) = _
    rw [hn, one_mul])

lemma path_none (t) : L.path none t = Gm.loop (Sp.pt s) t := by
  apply (Gm.ptEquiv _).injective
  apply Units.ext
  rw [Gm.ptEquiv_loop, coord_path, genLoop_apply, coe_cexp]
  rfl

variable {R R' : Type} [Ring R] [Ring R']

/-- Evaluation on a path, i.e. the relative homology basis vector,
as functional on relative cohomology. -/
def eval (i : Option ι) :
    (cell marks).HB (Sp.pt s) R 1 →ₗ[R] R where
  toFun x := relValue (incl s marks) (L.path i)
      (pairB (Sp.pt s) R 1 (includeMarks marks) x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' _ _ := by rw [map_smul, relValue_smul]; rfl

lemma eval_apply (i) (x : (cell marks).HB (Sp.pt s) R 1) :
    L.eval i x = relValue (incl s marks) (L.path i)
      (pairB (Sp.pt s) R 1 (includeMarks marks) x) := rfl

lemma eval_post (f : R →+ R') (i) (x : (cell marks).HB (Sp.pt s) R 1) :
    L.eval i ((cell marks).postS (SFT.anFunctor _) 1 f x) = f (L.eval i x) := by
  have e : pairB (Sp.pt s) R' 1 (includeMarks marks)
      ((cell marks).postS (SFT.anFunctor _) 1 f x) =
      (relPost (incl s marks) f).H 1 (pairB (Sp.pt s) R 1 (includeMarks marks) x) :=
    pairS_postS (SFT.anFunctor _) R (includeMarks marks) f x
  rw [eval_apply, eval_apply, e, relValue_post]

end Choice

end OAI.NumberTheory.Transcendence.MumfordTate.Example
