module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle

/-!
# Abelian columns

`A.SectionsOn U` for `U : Sh S`; `A.step n` iterated sky; `A.Cell U n`
sections of step n; coboundary `A.δ`. We inherit step constructions
from complexes using the everywhere-`A`, d=0 complex `A.flatCx`.

Low discontinuous readout: `read0`, `read1`, `read2`, natural
isomorphisms under which the coboundaries become `δ0`, `δ1`.
(Deeper definitional equalities on iterated skies may be
extremely expensive; we derive the index-2 formula from
a recursive evaluation one outer sky layer at a time.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}

namespace AbSh

abbrev SectionsOn (A : AbSh S) (U : Sh S) := U.sheets.Hom A.sheets

lemma sectionsOn_ext {s t : A.SectionsOn U} (h : ∀ p x, s p x = t p x) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

namespace Arrow

def onSection (f : A.Arrow B) (k : Sh.Piece f.base U V) :
    A.SectionsOn U →+ B.SectionsOn V where
  toFun s := ⟨fun p x => f.app p (s _ (k.app p x)),
    f.map.comp ((f.base.pull_map s.map).comp k.map)⟩
  map_zero' := sectionsOn_ext fun _ _ => map_zero _
  map_add' _ _ := sectionsOn_ext fun _ _ => map_add ..

lemma onSection_apply (f : A.Arrow B) (k : Sh.Piece f.base U V) (s p x) :
    f.onSection k s p x = f.app p (s _ (k.app p x)) := rfl

@[simp] lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl

lemma comp_onSection (g : B.Arrow C) (f : A.Arrow B)
    (k : Sh.Piece f.base U V) (l : Sh.Piece g.base V W) :
    (g.comp f).onSection (k.trans l) = (g.onSection l).comp (f.onSection k) := rfl

lemma onSection_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) :
    f.onSection k = f'.onSection k' := by
  cases h
  refine AddMonoidHom.ext fun s => sectionsOn_ext fun p x => ?_
  rw [onSection_apply, onSection_apply, ← hk p rfl]

lemma Semilinear.onSection [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
    (h : f.Semilinear σ) (k : Sh.Piece f.base U V) (r : K) (s) :
    f.onSection k (r • s) = σ r • f.onSection k s :=
  sectionsOn_ext fun p _ => h p r _

lemma Linear.onSection [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
    (h : f.Linear K) (k : Sh.Piece f.base U V) (r : K) (s) :
    f.onSection k (r • s) = r • f.onSection k s :=
  h.semi.onSection k r s

end Arrow

def res (A : AbSh S) (k : U'.Hom U) : A.SectionsOn U →+ A.SectionsOn U' :=
  (Arrow.id A).onSection (.ofHom k)

lemma res_apply (A : AbSh S) (k : U'.Hom U) (s p x) : A.res k s p x = s p (k p x) := rfl

@[simp] lemma res_id : A.res (U.sheets.id) = .id _ := rfl

lemma res_comp (A : AbSh S) (l : U'.Hom U) (k : U''.Hom U') :
    A.res (l.comp k) = (A.res k).comp (A.res l) := rfl

@[simp] lemma res_smul [A.Scalar K] (k : U'.Hom U) (r : K) (s) :
    A.res k (r • s) = r • A.res k s := rfl

namespace Hom

def onSection (f : A.Hom A') (U : Sh S) :
    A.SectionsOn U →+ A'.SectionsOn U :=
  f.arrow.onSection (.id U)

lemma onSection_apply (f : A.Hom A') (U : Sh S) (s p x) :
    f.onSection U s p x = f.app p (s p x) := rfl

@[simp] lemma id_onSection (U : Sh S) :
    (id A).onSection U = .id _ := rfl

lemma comp_onSection (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl

lemma res_onSection (f : A.Hom A') (k : U'.Hom U) :
    (A'.res k).comp (f.onSection U) = (f.onSection U').comp (A.res k) := rfl

lemma Semilinear.onSection [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
    (h : f.Semilinear σ) (U : Sh S) (r : K) (s) :
    f.onSection U (r • s) = σ r • f.onSection U s :=
  h.arrow.onSection _ _ _

lemma Linear.onSection [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
    (h : f.Linear K) (U : Sh S) (r : K) (s) :
    f.onSection U (r • s) = r • f.onSection U s :=
  h.arrow.onSection _ _ _

@[simp] lemma zero_onSection (U : Sh S) : (0 : A.Hom A').onSection U = 0 := rfl

lemma add_onSection (f g : A.Hom A') (U : Sh S) :
    (f + g).onSection U = f.onSection U + g.onSection U := rfl

end Hom
end AbSh

/-! ## Term lemmas -/

variable (i : ℤ)

namespace CxSh.Hom

variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}

lemma term_id : (id X).term i = .id _ := rfl
lemma term_comp (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).term i = (g.term i).comp (f.term i) := rfl
lemma term_arrow (f : X.Hom Y) : f.arrow.term i = (f.term i).arrow := rfl

lemma term_zero : (0 : X.Hom Y).term i = 0 := rfl
lemma term_add (f g : X.Hom Y) : (f+g).term i = f.term i + g.term i := rfl

lemma Semilinear.term [X.Scalar K] [Y.Scalar L] {f : X.Hom Y}
    (h : f.Semilinear σ) : (f.term i).Semilinear σ := fun p => h p i

lemma Linear.term [X.Scalar K] [Y.Scalar K] {f : X.Hom Y}
    (h : f.Linear K) : (f.term i).Linear K := fun p => h p i

lemma onSection_f (f : X.Hom Y) (U : Sh S) :
    (f.onSection U).f i = (f.term i).onSection U := rfl

end CxSh.Hom
namespace CxSh.Arrow

variable {X : CxSh S} {Y : CxSh T} {Z : CxSh R}

lemma term_id : (id X).term i = .id _ := rfl
lemma term_comp (g : Y.Arrow Z) (f : X.Arrow Y) :
    (g.comp f).term i = (g.term i).comp (f.term i) := rfl

lemma Semilinear.term [X.Scalar K] [Y.Scalar L] {f : X.Arrow Y}
    (h : f.Semilinear σ) : (f.term i).Semilinear σ := fun p => h p i

lemma Linear.term [X.Scalar K] [Y.Scalar K] {f : X.Arrow Y}
    (h : f.Linear K) : (f.term i).Linear K := fun p => h p i

lemma onSection_f (f : X.Arrow Y) (k : Sh.Piece f.base U V) :
    (f.onSection k).f i = (f.term i).onSection k := rfl

end CxSh.Arrow

namespace AbSh

/-! ## Iterated skies and cofaces -/

@[implicit_reducible]
def flatCx (A : AbSh S) : CxSh S where
  stalk p := {
    E _ := A.stalk p
    d _ := 0
    d_d _ _ _ := rfl
  }
  sheets _ := A.sheets
  additive _ := A.additive
  d_map _ _ _ _ := A.sheets.good_zero _

instance [A.Scalar K] : A.flatCx.Scalar K where
  scalar p := {
    inst _ := inferInstanceAs (Module K (A.stalk p))
    d_smul _ r _ := (show r • (0 : A.stalk p) = 0 from smul_zero _).symm
  }
  map _ _ := A.sheets.map_scalar _

def Hom.flatCx (f : A.Hom A') : A.flatCx.Hom A'.flatCx where
  app p := {
    f _ := f.app p
    comm _ _ := (map_zero _).symm
  }
  map _ := f.map

@[implicit_reducible]
def Arrow.flatCx (f : A.Arrow B) : A.flatCx.Arrow B.flatCx where
  base := f.base
  app p := {
    f _ := f.app p
    comm _ _ := (map_zero _).symm
  }
  map _ := f.map

@[implicit_reducible]
def step (A : AbSh S) (n : ℕ) : AbSh S := (A.flatCx.step n).term 0

instance [A.Scalar K] (n : ℕ) : (A.step n).Scalar K :=
  inferInstanceAs (((A.flatCx.step n).term 0).Scalar K)

instance [A.Scalar K] : A.sky.Scalar K :=
  inferInstanceAs ((A.step 0).Scalar K)

lemma step_zero (A : AbSh S) : A.step 0 = A.sky := rfl

lemma step_succ (A : AbSh S) (n : ℕ) : A.step (n+1) = (A.step n).sky := rfl

def coface (A : AbSh S) {n : ℕ} (a : Fin (n+2)) :
    (A.step n).Hom (A.step (n+1)) := (A.flatCx.coface a).term 0

lemma coface_zero (A : AbSh S) {n : ℕ} :
    A.coface (0 : Fin (n+2)) = (A.step n).coact := by
  cases n <;> rfl

lemma coface_one (A : AbSh S) : A.coface (1 : Fin 2) = A.coact.sky := rfl

lemma coface_succ (A : AbSh S) {n : ℕ} (a : Fin (n+2)) :
    A.coface a.succ = (A.coface a).sky := rfl

lemma coface_linear [A.Scalar K] {n : ℕ} (a : Fin (n+2)) : (A.coface a).Linear K :=
  (A.flatCx.coface_linear a).term 0

lemma coact_linear [A.Scalar K] : A.coact.Linear K :=
  A.flatCx.coact_linear.term 0

namespace Arrow

@[implicit_reducible]
def step (f : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  (f.flatCx.step n).term 0

lemma step_zero_col (f : A.Arrow B) : f.step 0 = f.sky := rfl

lemma step_succ (f : A.Arrow B) (n : ℕ) :
    f.step (n+1) = (f.step n).sky := rfl

lemma step_id (n : ℕ) : (id A).step n = .id _ :=
  congrArg (fun f => f.term 0) (CxSh.Arrow.step_id (A := A.flatCx) n)

lemma step_comp (g : B.Arrow C) (f : A.Arrow B) (n : ℕ) :
    (g.comp f).step n = (g.step n).comp (f.step n) :=
  congrArg (fun f => f.term 0) (g.flatCx.step_comp f.flatCx n)

lemma coface (f : A.Arrow B) {n : ℕ} (a : Fin (n+2)) :
    (B.coface a).arrow.comp (f.step n) =
      (f.step (n+1)).comp (A.coface a).arrow :=
  congrArg (fun f => f.term 0) (f.flatCx.coface a)

lemma Semilinear.step [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
    (h : f.Semilinear σ) (n : ℕ) : (f.step n).Semilinear σ :=
  ((show f.flatCx.Semilinear σ from fun p _ => h p).step n).term 0

lemma Linear.step [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
    (h : f.Linear K) (n : ℕ) : (f.step n).Linear K :=
  h.semi.step n

end Arrow

namespace Hom

@[implicit_reducible]
def step (f : A.Hom A') (n : ℕ) : (A.step n).Hom (A'.step n) :=
  (f.flatCx.step n).term 0

lemma step_zero_col (f : A.Hom A') : f.step 0 = f.sky := rfl

lemma step_succ (f : A.Hom A') (n : ℕ) :
    f.step (n+1) = (f.step n).sky := rfl

lemma step_id (n : ℕ) : (id A).step n = .id _ :=
  congrArg (fun f => f.term 0) (CxSh.Hom.step_id (A := A.flatCx) n)

lemma step_comp (g : A'.Hom A'') (f : A.Hom A') (n : ℕ) :
    (g.comp f).step n = (g.step n).comp (f.step n) :=
  congrArg (fun f => f.term 0) (g.flatCx.step_comp f.flatCx n)

lemma coface (f : A.Hom A') {n : ℕ} (a : Fin (n+2)) :
    (A'.coface a).comp (f.step n) =
      (f.step (n+1)).comp (A.coface a) :=
  congrArg (fun f => f.term 0) (f.flatCx.coface a)

lemma Semilinear.step [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
    (h : f.Semilinear σ) (n : ℕ) : (f.step n).Semilinear σ :=
  ((show f.flatCx.Semilinear σ from fun p _ => h p).step n).term 0

lemma Linear.step [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
    (h : f.Linear K) (n : ℕ) : (f.step n).Linear K :=
  h.semi.step n

end Hom

lemma Hom.arrow_step (f : A.Hom A') (n : ℕ) :
    (f.step n).arrow = f.arrow.step n :=
  congrArg (fun f => f.term 0) (f.flatCx.arrow_step n)

lemma Hom.step_zero (n : ℕ) : (0 : A.Hom A').step n = 0 :=
  congrArg (fun f => f.term 0) (CxSh.Hom.step_zero (A := A.flatCx) (B := A'.flatCx) n)

lemma Hom.step_add (f g : A.Hom A') (n : ℕ) :
    (f+g).step n = f.step n + g.step n :=
  congrArg (fun f => f.term 0) (f.flatCx.step_add g.flatCx n)

end AbSh
namespace CxSh

variable {X : CxSh S}

lemma term_step (X : CxSh S) (n : ℕ) : (X.step n).term i = (X.term i).step n := rfl
lemma term_coact (X : CxSh S) : X.coact.term i = (X.term i).coact := rfl

lemma Hom.term_step {Y : CxSh S} (f : X.Hom Y) (n : ℕ) :
    (f.step n).term i = (f.term i).step n := rfl

lemma Arrow.term_step {Y : CxSh T} (f : X.Arrow Y) (n : ℕ) :
    (f.step n).term i = (f.term i).step n := rfl

lemma term_coface (X : CxSh S) {n : ℕ} (a : Fin (n+2)) :
    (X.coface a).term i = (X.term i).coface a := by
  induction n with
  | zero =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => rfl
  | succ n ih =>
    cases a using Fin.cases with
    | zero => rfl
    | succ a => exact congrArg AbSh.Hom.sky (ih a)

end CxSh

/-! ## The abelian cochain terms and differentials -/

namespace AbSh
open Cx.Semi

abbrev Cell (A : AbSh S) (U : Sh S) (n : ℕ) := (A.step n).SectionsOn U

def δ (A : AbSh S) (U : Sh S) (n : ℕ) : A.Cell U n →+ A.Cell U (n+1) :=
  alt (fun a => (A.coface a).onSection U)

lemma δ_apply (A : AbSh S) (U : Sh S) (n : ℕ) (s) :
    A.δ U n s = alt (fun a => (A.coface a).onSection U s) :=
  alt_apply _ s

end AbSh

lemma CxSh.tower_d_f (X : CxSh S) (U : Sh S) (n : ℕ) :
    ((X.cosimp.sec U).tower.d n).f i = (X.term i).δ U n := by
  rw [Cx.Semi.tower_d, Cx.Semi.alt_f]
  exact Cx.Semi.alt_congr fun a =>
    congrArg (fun f => f.onSection U) (X.term_coface i a)

namespace AbSh
open Cx.Semi

lemma δ_flatCx (A : AbSh S) (U : Sh S) (n : ℕ) :
    A.δ U n = ((A.flatCx.cosimp.sec U).tower.d n).f 0 :=
  (A.flatCx.tower_d_f 0 U n).symm

@[simp] lemma δ_δ (A : AbSh S) (U : Sh S) (n : ℕ) (s) :
    A.δ U (n+1) (A.δ U n s) = 0 := by
  rw [δ_flatCx, δ_flatCx]
  exact Cx.Tower.d_d_f _ _ _

@[simp] lemma δ_smul [A.Scalar K] (U : Sh S) (n : ℕ) (r : K) (s) :
    A.δ U n (r • s) = r • A.δ U n s := by
  rw [δ_flatCx]
  exact Cx.Tower.d_f_smul _ _ _

namespace Arrow

def cell (f : A.Arrow B) (k : Sh.Piece f.base U V) (n : ℕ) :
    A.Cell U n →+ B.Cell V n :=
  (f.step n).onSection k

lemma δ_cell (f : A.Arrow B) (k : Sh.Piece f.base U V) (n : ℕ) (s) :
    B.δ V n (f.cell k n s) = f.cell k (n+1) (A.δ U n s) := by
  rw [δ_flatCx, δ_flatCx]
  exact (f.flatCx.cosimp.sec k).tower.comm_f n s

lemma cell_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) (n : ℕ) :
    f.cell k n = f'.cell k' n :=
  onSection_congr (congrArg (fun f => f.step n) h) hk

@[simp] lemma id_cell (n : ℕ) : (id A).cell (.id U) n = .id _ :=
  onSection_congr (f := (id A).step n) (f' := id _) (k := .id U) (k' := .id U)
    (step_id n) fun _ _ _ => rfl

lemma comp_cell (g : B.Arrow C) (f : A.Arrow B)
    (k : Sh.Piece f.base U V) (l : Sh.Piece g.base V W) (n : ℕ) :
    (g.comp f).cell (k.trans l) n = (g.cell l n).comp (f.cell k n) :=
  onSection_congr (f := (g.comp f).step n) (f' := (g.step n).comp (f.step n))
    (k := k.trans l) (k' := k.trans l) (step_comp _ _ _) fun _ _ _ => rfl

lemma Semilinear.cell [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
    (h : f.Semilinear σ) (k : Sh.Piece f.base U V) (n : ℕ) (r : K) (s) :
    f.cell k n (r • s) = σ r • f.cell k n s :=
  (h.step n).onSection k r s

lemma Linear.cell [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
    (h : f.Linear K) (k : Sh.Piece f.base U V) (n : ℕ) (r : K) (s) :
    f.cell k n (r • s) = r • f.cell k n s :=
  h.semi.cell k n r s

lemma id_cell_ofHom (k : U'.Hom U) (n : ℕ) :
    (id A).cell (.ofHom k) n = (A.step n).res k :=
  onSection_congr (f := (id A).step n) (f' := id _) (k := .ofHom k) (k' := .ofHom k)
    (step_id n) fun _ _ _ => rfl

end Arrow

lemma δ_res (A : AbSh S) (k : U'.Hom U) (n : ℕ) (s) :
    A.δ U' n ((A.step n).res k s) = (A.step (n+1)).res k (A.δ U n s) := by
  rw [← Arrow.id_cell_ofHom, ← Arrow.id_cell_ofHom, Arrow.δ_cell]

namespace Hom

def cell (f : A.Hom A') (U : Sh S) (n : ℕ) : A.Cell U n →+ A'.Cell U n :=
  (f.step n).onSection U

lemma arrow_cell (f : A.Hom A') (U : Sh S) (n : ℕ) :
    f.arrow.cell (.id U) n = f.cell U n :=
  Arrow.onSection_congr (f := f.arrow.step n) (f' := (f.step n).arrow)
    (k := .id U) (k' := .id U) (f.arrow_step n).symm fun _ _ _ => rfl

lemma δ_cell (f : A.Hom A') (U : Sh S) (n : ℕ) (s) :
    A'.δ U n (f.cell U n s) = f.cell U (n+1) (A.δ U n s) := by
  rw [← arrow_cell, ← arrow_cell, Arrow.δ_cell]

@[simp] lemma id_cell (U : Sh S) (n : ℕ) : (id A).cell U n = .id _ := by
  rw [cell, step_id, id_onSection]

lemma comp_cell (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) (n : ℕ) :
    (g.comp f).cell U n = (g.cell U n).comp (f.cell U n) := by
  rw [cell, cell, cell, step_comp, comp_onSection]

@[simp] lemma zero_cell (U : Sh S) (n : ℕ) : (0 : A.Hom A').cell U n = 0 := by
  rw [cell, step_zero, zero_onSection]

lemma add_cell (f g : A.Hom A') (U : Sh S) (n : ℕ) :
    (f+g).cell U n = f.cell U n + g.cell U n := by
  rw [cell, cell, cell, step_add, add_onSection]

lemma Semilinear.cell [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
    (h : f.Semilinear σ) (U : Sh S) (n : ℕ) (r : K) (s) :
    f.cell U n (r • s) = σ r • f.cell U n s :=
  (h.step n).onSection U r s

lemma Linear.cell [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
    (h : f.Linear K) (U : Sh S) (n : ℕ) (r : K) (s) :
    f.cell U n (r • s) = r • f.cell U n s :=
  h.semi.cell U n r s

lemma res_cell (f : A.Hom A') (k : U'.Hom U) (n : ℕ) (s) :
    (A'.step n).res k (f.cell U n s) = f.cell U' n ((A.step n).res k s) := rfl

end Hom

lemma Arrow.square_cell {B' : AbSh T} {f : A.Arrow B} {g : A'.Arrow B'}
    {a : A.Hom A'} {b : B.Hom B'} (h : b.arrow.comp f = g.comp a.arrow)
    {k : Sh.Piece f.base U V} {l : Sh.Piece g.base U V}
    (hk : ∀ p (e : f.base p = g.base p) x, e ▸ k.app p x = l.app p x) (n : ℕ) (s) :
    b.cell V n (f.cell k n s) = g.cell l n (a.cell U n s) := by
  have e := cell_congr (f := b.arrow.comp f) (f' := g.comp a.arrow)
    (k := k.trans (.id _)) (k' := (Sh.Piece.id _).trans l) h hk n
  rw [comp_cell, comp_cell, Hom.arrow_cell, Hom.arrow_cell] at e
  exact DFunLike.congr_fun e s

lemma cell_subsingleton (A : AbSh S) (h : ∀ p, Subsingleton (A.stalk p))
    (U : Sh S) (n : ℕ) : Subsingleton (A.Cell U n) := by
  have hz : Hom.id A = 0 := by
    ext p x
    exact (h p).allEq ..
  have H (x : A.Cell U n) : x = 0 := by
    change AddMonoidHom.id _ x = 0
    rw [← Hom.id_cell, hz, Hom.zero_cell]
    rfl
  exact ⟨fun x y => (H x).trans (H y).symm⟩

/-! ### Extract and augmentation -/

def extractSky (A : AbSh S) (U : Sh S) :
    A.sky.SectionsOn U →+ (∀ p, U p → A.stalk p) where
  toFun s p x := Site.G.extractAddHom (s p x)
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add ..

lemma extractSky_bijective (A : AbSh S) (U : Sh S) : Bijective (A.extractSky U) :=
  (Site.G.skyEquiv U.sheets _).bijective

lemma extractSky_coact (A : AbSh S) (U : Sh S) (s) :
    A.extractSky U (A.coact.onSection U s) = s.app :=
  funext fun p => funext fun _ => A.sheets.extract_coact p _

lemma Hom.extractSky (f : A.Hom A') (U : Sh S) (s) :
    A'.extractSky U (f.sky.onSection U s) =
      fun p x => f.app p (A.extractSky U s p x) :=
  funext fun p => funext fun x => Site.G.extract_map (fun _ => f.app _) (s p x)

lemma Arrow.extractSky (f : A.Arrow B) (k : Sh.Piece f.base U V) (s) :
    B.extractSky V (f.sky.onSection k s) =
      fun p x => f.app p (A.extractSky U s _ (k.app p x)) :=
  funext fun p => funext fun x =>
    f.base.extract_gOver (A := fun p => A.stalk p) (fun q => f.app q) (s _ (k.app p x))

def aug (A : AbSh S) (U : Sh S) : A.SectionsOn U →+ A.Cell U 0 :=
  A.coact.onSection U

lemma aug_injective (A : AbSh S) (U : Sh S) : Injective (A.aug U) :=
  fun _ _ e => Sheets.Hom.ext <| by
    rw [← extractSky_coact, ← extractSky_coact]
    exact congrArg _ e

@[simp] lemma aug_smul [A.Scalar K] (U : Sh S) (r : K) (s) :
    A.aug U (r • s) = r • A.aug U s :=
  A.coact_linear.onSection U r s

lemma Arrow.cell_aug (f : A.Arrow B) (k : Sh.Piece f.base U V) (s) :
    f.cell k 0 (A.aug U s) = B.aug V (f.onSection k s) :=
  sectionsOn_ext fun p _ => (f.coact_app p _).symm

lemma Hom.cell_aug (f : A.Hom A') (U : Sh S) (s) :
    f.cell U 0 (A.aug U s) = A'.aug U (f.onSection U s) :=
  sectionsOn_ext fun p _ => (f.map.coact p _).symm

lemma res_aug (A : AbSh S) (k : U'.Hom U) (s) :
    (A.step 0).res k (A.aug U s) = A.aug U' (A.res k s) := rfl

lemma δ_col_zero (A : AbSh S) (U : Sh S) (s) :
    A.δ U 0 s = A.sky.coact.onSection U s - A.coact.sky.onSection U s := by
  rw [δ_apply, alt_succ, alt_succ, alt_nil, sub_zero]
  rfl

@[simp] lemma δ_aug (A : AbSh S) (U : Sh S) (s) : A.δ U 0 (A.aug U s) = 0 := by
  erw [δ_col_zero, sub_eq_zero]
  exact (A.coact.cell_aug U s).symm

lemma exact_aug (A : AbSh S) (U : Sh S) : Exact (A.aug U) (A.δ U 0) := by
  intro s
  constructor
  · intro h
    erw [δ_col_zero, sub_eq_zero] at h
    replace h := congrArg (A.sky.extractSky U) h
    rw [extractSky_coact, Hom.extractSky] at h
    refine ⟨⟨A.extractSky U s, ?_⟩, Sheets.Hom.ext h.symm⟩
    intro _ _ ht
    refine A.coact.map.reflect
      (fun p => LeftInverse.injective (A.sheets.extract_coact p)) ?_
    exact (s.map ht).congr fun p _ => congrFun (congrFun h p) _
  · rintro ⟨t,rfl⟩
    exact δ_aug ..

/-! ### Global extraction to discontinuous cochains -/

def extract (A : AbSh S) : A.sky.SectionsOn (Sh.const S Unit) →+ A.D0 where
  toFun s p := A.extractSky (Sh.const S Unit) s p ()
  map_zero' := by simp; rfl
  map_add' _ _ := by simp; rfl

lemma extract_bijective (A : AbSh S) : Bijective A.extract := by
  constructor
  · intro s t e
    exact (A.extractSky_bijective (Sh.const S Unit)).1 <| funext fun p => funext fun _ => congrFun e p
  · intro x
    obtain ⟨s,e⟩ := (A.extractSky_bijective (Sh.const S Unit)).2 (fun p _ => x p)
    exact ⟨s,funext fun p => congrFun (congrFun e p) ()⟩

lemma extract_aug (A : AbSh S) (s : A.SectionsOn (Sh.const S Unit)) :
    A.extract (A.aug (Sh.const S Unit) s) = fun p => s p () :=
  funext fun p => congrFun (congrFun (A.extractSky_coact (Sh.const S Unit) s) p) ()

lemma global_extract (A : AbSh S) (s : A.sky.SectionsOn (Sh.const S Unit)) :
    Site.G.global (A.extract s) = fun p => s p () := by
  let t : A.sky.SectionsOn (Sh.const S Unit) := A.sky.sheets.mkGlobal _
    (Site.G.sheets_global (A.extract s))
  have e : t = s := A.extract_bijective.1 <| funext <| Site.G.extract_global _
  exact congrArg (fun x : A.sky.SectionsOn (Sh.const S Unit) => fun p => x p ()) e

lemma Arrow.extract (f : A.Arrow B) (s) :
    B.extract (f.sky.onSection (.unit _ _) s) = f.d0 (A.extract s) :=
  funext fun p => congrFun (congrFun (f.extractSky (.unit _ (Sh.const T Unit)) s) p) ()

lemma Hom.extract (f : A.Hom A') (s) :
    A'.extract (f.sky.onSection (Sh.const S Unit) s) = f.d0 (A.extract s) :=
  funext fun p => congrFun (congrFun (f.extractSky (Sh.const S Unit) s) p) ()

def read0 (A : AbSh S) : A.Cell (Sh.const S Unit) 0 →+ A.D0 := A.extract

def readNext (A : AbSh S) (n : ℕ) : A.Cell (Sh.const S Unit) (n+1) →+ (A.step n).D0 :=
  (A.step n).extract

lemma readNext_bijective (A : AbSh S) (n : ℕ) : Bijective (A.readNext n) :=
  (A.step n).extract_bijective

def read1 (A : AbSh S) : A.Cell (Sh.const S Unit) 1 →+ A.D1 := A.readNext 0
def read2 (A : AbSh S) : A.Cell (Sh.const S Unit) 2 →+ A.D2 := A.readNext 1

lemma read0_bijective (A : AbSh S) : Bijective A.read0 := A.extract_bijective
lemma read1_bijective (A : AbSh S) : Bijective A.read1 := A.readNext_bijective 0
lemma read2_bijective (A : AbSh S) : Bijective A.read2 := A.readNext_bijective 1

lemma read0_aug (A : AbSh S) (s : A.SectionsOn (Sh.const S Unit)) :
    A.read0 (A.aug _ s) = fun p => s p () :=
  A.extract_aug s

set_option backward.isDefEq.respectTransparency.types false in
lemma read1_δ (A : AbSh S) (s) :
    A.read1 (A.δ _ 0 s) = A.δ0 (A.read0 s) := by
  rw [δ_col_zero]
  change A.sky.extract
     (@Sub.sub (A.sky.sky.SectionsOn (Sh.const S Unit)) inferInstance
       (A.sky.aug _ s) (A.coact.sky.onSection _ s)) =
    @Sub.sub A.sky.D0 inferInstance (Site.G.global (A.extract s)) (A.coact.d0 (A.extract s))
  erw [map_sub, extract_aug, Hom.extract, global_extract]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma readNext_δ (A : AbSh S) (n : ℕ) (s) :
    A.readNext (n+1) (A.δ _ (n+1) s) =
      @Sub.sub (A.step (n + 1)).D0 inferInstance (Site.G.global (A.readNext n s))
        (alt (fun a => (A.coface a).d0 (A.readNext n s))) := by
  rw [δ_apply, alt_succ, coface_zero, map_sub, map_alt]
  refine congrArg₂ (· - ·) ?_ (alt_congr fun a => ?_)
  · exact ((A.step (n+1)).extract_aug s).trans ((A.step n).global_extract s).symm
  · rw [coface_succ]
    exact (A.coface a).extract s

lemma read2_δ (A : AbSh S) (s) :
    A.read2 (A.δ _ 1 s) = A.δ1 (A.read1 s) := by
  rw [read2, readNext_δ, alt_succ, alt_succ, alt_nil, sub_zero, coface_zero,
    show (0 : Fin 1).succ = 1 from rfl, coface_one]
  let u := A.read1 s
  let x : A.D2 := Site.G.global u
  let y : A.D2 := A.sky.coact.d0 u
  let z : A.D2 := A.coact.sky.d0 u
  change x - (y - z) = A.δ1 u
  exact (sub_sub_eq_add_sub x y z).trans ((add_sub_right_comm x z y).trans rfl)

namespace Arrow

lemma readNext_cell (f : A.Arrow B) (n : ℕ) (s) :
    B.readNext n (f.cell (.unit _ _) (n+1) s) = (f.step n).d0 (A.readNext n s) :=
  (f.step n).extract s

lemma read0_cell (f : A.Arrow B) (s) :
    B.read0 (f.cell (.unit _ _) 0 s) = f.d0 (A.read0 s) :=
  f.extract s

lemma read1_cell (f : A.Arrow B) (s) :
    B.read1 (f.cell (.unit _ _) 1 s) = f.d1 (A.read1 s) :=
  f.readNext_cell 0 s

lemma read2_cell (f : A.Arrow B) (s) :
    B.read2 (f.cell (.unit _ _) 2 s) = f.d2 (A.read2 s) :=
  f.readNext_cell 1 s

end Arrow

namespace Hom

lemma readNext_cell (f : A.Hom A') (n : ℕ) (s) :
    A'.readNext n (f.cell (Sh.const S Unit) (n+1) s) = (f.step n).d0 (A.readNext n s) :=
  (f.step n).extract s

lemma read0_cell (f : A.Hom A') (s) :
    A'.read0 (f.cell (Sh.const S Unit) 0 s) = f.d0 (A.read0 s) :=
  f.extract s

lemma read1_cell (f : A.Hom A') (s) :
    A'.read1 (f.cell (Sh.const S Unit) 1 s) = f.d1 (A.read1 s) :=
  f.readNext_cell 0 s

lemma read2_cell (f : A.Hom A') (s) :
    A'.read2 (f.cell (Sh.const S Unit) 2 s) = f.d2 (A.read2 s) :=
  f.readNext_cell 1 s

end Hom

end AbSh
end OAI.NumberTheory.Transcendence
