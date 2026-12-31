module

public import OAI.NumberTheory.Langlands.Probe.Koszul
public import OAI.NumberTheory.Langlands.DG.KillSpec.KillCpx
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.Cube.Total

/-!
# Probe shape (P4 windows:probes)

* `Probe.shape G d`: probes over axis group G, with dimensions d.
  A probe is a diagram on this shape; over coefficient category T its
  category is `cat G d T`. A pencil into T means the same diagram.
* Convention: levels are widths/exponents on the **tester** side; arrows
  are linear combinations of monomial sections. Positive monomial
  coordinates give the axis Koszul cubes whose total objects we kill in the
  stable hull.
* `Probe.spec G d` underlying KillSpec. Use that API (`incl`, `under`,
  `read`, `lift`, `run` etc.) to make or operate on probes, or the
  abbreviations here for the main operations. E.g. `lines` is spec.run.
* `corner d x`: vertex at level x. `eval`: evaluation, h-functor; defeq
  the value of the functor `panel` from Line.

-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory Limits

variable {ι : Type} (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (d : ι → ℕ)

variable {G} in
/-- Koszul total complex. -/
abbrev ks (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) : (cpx (Line G d)).Obj :=
  Cube.tot (koszul d x i hh)

/-- Specification to kill Koszul totals. -/
def spec : KillSpec (cpx (Line G d)) where
  rel U := ∃ x i h, ∃ (hh : 0 ≤ h), U = ks d x i hh

/-- Probe shape. -/
@[reducible] def shape := (spec G d).shape

/-- Probe category. -/
@[reducible] def cat (T : DGCat) := shape G d ⤇ T

/-- Family of evaluation functors. -/
abbrev panel (T : DGCat) : Line G d ⥤ ((cat G d T).Obj ⥤ T.Obj) :=
  (spec G d).screen T

variable {G} in
/-- Corner of the shape corresponding to a line. -/
abbrev corner (x : ι → G) : (shape G d).Obj :=
  (spec G d).corner (bundle d x)

/-- Evaluation at a corner. -/
abbrev eval (T : DGCat) (x : ι → G) : (cat G d T).Obj ⥤ T.Obj :=
  (vert T (corner d x)).h

lemma eval_exact (T : DGCat) [Stable T] (x : ι → G) :
    TriCat.Exact (C := (cat G d T).triCat) (D := T.triCat) (eval G d T x) :=
  (vert T (corner d x)).exact

lemma panel_obj (T : DGCat) (x : ι → G) :
    (panel G d T).obj (bundle d x) = eval G d T x := rfl

variable {G d} {T : DGCat}

/-- Evaluated line functor of a probe (pencil). -/
abbrev lines (f : Diag (shape G d) T) : Line G d ⥤ T.Obj :=
  (spec G d).run f

lemma lines_obj (f : Diag (shape G d) T) (x) :
    (lines f).obj (bundle d x) = f.ob (corner d x) := rfl

lemma kills (f : Diag (shape G d) T) (x i) {h : G} (hh : 0 ≤ h) :
    IsZero (f.ob (ks d x i hh)) :=
  (spec G d).killed f _ ⟨_,_,_,hh,rfl⟩

/-- Constructor from an enhanced functor on complexes. -/
abbrev ofKS (F : Enh (cpx (Line G d)) T)
    (p : ∀ x i h (hh : 0 ≤ h), IsZero (F.ob (ks d x i hh))) :
    Diag (shape G d) T :=
  (spec G d).lift F (by rintro _ ⟨_,_,_,hh,rfl⟩; exact p _ _ _ hh)

lemma lines_ofKS (F : Enh (cpx (Line G d)) T) (p) :
    lines (ofKS F p) = cpx.ι _ ⋙ F.h :=
  (spec G d).run_lift F _

lemma lines_comp {S : DGCat.{0}} (F : Enh S T) (f : Diag (shape G d) S) :
    lines (F.comp f) = lines f ⋙ F.h :=
  (spec G d).run_comp ..

end OAI.NumberTheory.Langlands.Probe
