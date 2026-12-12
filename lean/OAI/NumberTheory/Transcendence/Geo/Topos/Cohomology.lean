module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep

/-!
# The cohomology sheaves of a complex

`X.cycles i`, `X.H i`, `X.cyclesCl i`; `f.H i` on arrows.
`X.toH U i`: ordinary section-complex cohomology →
sections of the cohomology sheaf.
All defined by the corresponding stalk maps.
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {T' : Site}
variable {X : CxSh S} {X' : CxSh S} {X'' : CxSh S}
variable {Y : CxSh T} {Z : CxSh T'}
variable {i : ℤ}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}

section

variable (X i)

lemma cycles_open : (X.term i).IsOpenSub (fun p => (X.stalk p).cycles i) :=
  (X.d rfl).kernel_open

lemma boundaries_open : (X.term i).IsOpenSub (fun p => (X.stalk p).boundaries i) :=
  (X.d (sub_add_cancel i 1)).range_open

@[implicit_reducible]
def cycles : AbSh S :=
  (X.term i).sub _ (X.cycles_open i)

lemma cycles_stalk (p : S.pt) :
    (X.cycles i).stalk p = AddCommGrpCat.of ((X.stalk p).cycles i) := rfl

def cyclesVal : (X.cycles i).Hom (X.term i) :=
  (X.term i).subtype _ (X.cycles_open i)

lemma cycle_cyclesVal (p : S.pt) (x) :
    (X.stalk p).Cycle ((X.cyclesVal i).app p x) := x.2

lemma cyclesCl_open :
    (X.cycles i).sheets.KernelPairOpen (fun p => (X.stalk p).cyclesCl i) := by
  intro U s t hs ht p x e
  simp only [Cx.cyclesCl_apply] at e
  obtain ⟨V,y,j,rfl,h⟩ := X.boundaries_open i
    (((X.cyclesVal i).map hs).sub ((X.cyclesVal i).map ht)) x
    ((Cx.cl_eq_cl (X.cycle_cyclesVal i _ _) (X.cycle_cyclesVal i _ _)).mp e)
  refine ⟨V,y,j,rfl,fun q z => ?_⟩
  simp only [Cx.cyclesCl_apply]
  exact (Cx.cl_eq_cl (X.cycle_cyclesVal i _ _) (X.cycle_cyclesVal i _ _)).mpr (h q z)

lemma _root_.OAI.NumberTheory.Transcendence.Cx.cyclesCl_surjective (W : Cx) (n : ℤ) :
    Surjective (W.cyclesCl n) := by
  intro a
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
  exact ⟨⟨x,hx⟩, (Cx.cl_def hx).symm⟩

/-- Cohomology sheaf. -/
@[implicit_reducible]
def H : AbSh S where
  stalk p := (X.stalk p).H i
  sheets := (X.cycles i).sheets.quotient _ (X.cyclesCl_open i)
    (fun p => (X.stalk p).cyclesCl_surjective i)
  additive := Sheets.Map.additive_of_surjective
    (fun p => (X.stalk p).cyclesCl i)
    (Sheets.map_quotient ..)
    (fun p => (X.stalk p).cyclesCl_surjective i)

lemma H_stalk (p : S.pt) : (X.H i).stalk p = (X.stalk p).H i := rfl

def cyclesCl : (X.cycles i).Hom (X.H i) :=
  ⟨fun p => (X.stalk p).cyclesCl i, Sheets.map_quotient ..⟩

lemma cyclesCl_app (p : S.pt) :
    (X.cyclesCl i).app p = (X.stalk p).cyclesCl i := rfl

lemma cyclesCl_apply (p : S.pt) (x) :
    (X.cyclesCl i).app p x = (X.stalk p).cl ((X.cyclesVal i).app p x) :=
  Cx.cyclesCl_apply _

lemma cyclesCl_surjective (p : S.pt) : Surjective ((X.cyclesCl i).app p) :=
  (X.stalk p).cyclesCl_surjective i

lemma good_cl {U : S.Obj} {s : S.Fam (fun p => (X.stalk p).E i) U}
    (hs : (X.sheets i).Good s)
    (hc : ∀ p x, (X.stalk p).Cycle (s p x)) :
    (X.H i).sheets.Good (fun p x => (X.stalk p).cl (s p x)) := by
  have : (X.cycles i).sheets.Good (fun p x => ⟨s p x, hc p x⟩) := hs
  exact ((X.cyclesCl i).map this).congr (fun p x => X.cyclesCl_apply i p _)

end

namespace Arrow

@[implicit_reducible]
def cycles (f : X.Arrow Y) (i : ℤ) : (X.cycles i).Arrow (Y.cycles i) :=
  (f.term i).restrict (X.cycles_open i) (Y.cycles_open i)
    (fun p _ hx => Cx.Cycle.map hx (f.app p))

lemma H_cyclesCl (f : X.Arrow Y) (i : ℤ) (p : T.pt) (x) :
    (f.app p).H i ((X.cyclesCl i).app _ x) =
      (Y.cyclesCl i).app p ((f.cycles i).app p x) := by
  rw [cyclesCl_apply, cyclesCl_apply, Cx.Hom.H_cl _ (X.cycle_cyclesVal i _ x)]
  rfl

@[implicit_reducible]
def H (f : X.Arrow Y) (i : ℤ) : (X.H i).Arrow (Y.H i) where
  base := f.base
  app p := (f.app p).H i
  map := (f.base.pull_map (X.cyclesCl i).map).of_surjective
    (fun p => X.cyclesCl_surjective i (f.base p))
    (fun _ _ hs => ((Y.cyclesCl i).map ((f.cycles i).map hs)).congr
      (fun p _ => (f.H_cyclesCl i p _).symm))

lemma H_app (f : X.Arrow Y) (i : ℤ) (p : T.pt) :
    (f.H i).app p = (f.app p).H i := rfl

lemma cyclesCl_natural (f : X.Arrow Y) (i : ℤ) :
    (f.H i).comp (X.cyclesCl i).arrow =
      (Y.cyclesCl i).arrow.comp (f.cycles i) :=
  AbSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm)
    (fun p => heq_of_eq (AddMonoidHom.ext (f.H_cyclesCl i p)))

@[simp] lemma id_H (i : ℤ) : (id X).H i = .id _ :=
  AbSh.Arrow.ext rfl fun _ => heq_of_eq (Cx.Hom.id_H i)

lemma comp_H (g : Y.Arrow Z) (f : X.Arrow Y) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  AbSh.Arrow.ext rfl fun p => heq_of_eq (Cx.Hom.comp_H (g.app p) (f.app _) i)

end Arrow

namespace Hom

def cycles (f : X.Hom X') (i : ℤ) : (X.cycles i).Hom (X'.cycles i) :=
  (f.term i).restrict (X.cycles_open i) (X'.cycles_open i)
    (fun p _ hx => Cx.Cycle.map hx (f.app p))

def H (f : X.Hom X') (i : ℤ) : (X.H i).Hom (X'.H i) where
  app p := (f.app p).H i
  map := by
    rw [← Geom.pull_id (X.H i).sheets]
    exact (f.arrow.H i).map

lemma H_app (f : X.Hom X') (i : ℤ) (p : S.pt) :
    (f.H i).app p = (f.app p).H i := rfl

lemma H_arrow (f : X.Hom X') (i : ℤ) :
    (f.H i).arrow = f.arrow.H i := rfl

lemma cyclesCl_natural (f : X.Hom X') (i : ℤ) :
    (f.H i).comp (X.cyclesCl i) =
      (X'.cyclesCl i).comp (f.cycles i) := by
  ext p x
  exact f.arrow.H_cyclesCl i p x

@[simp] lemma id_H (i : ℤ) : (id X).H i = .id _ :=
  AbSh.Hom.ext (funext fun _ => Cx.Hom.id_H i)

lemma comp_H (g : X'.Hom X'') (f : X.Hom X') (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  AbSh.Hom.ext (funext fun p => Cx.Hom.comp_H (g.app p) (f.app p) i)

@[simp] lemma zero_H (i : ℤ) : (0 : X.Hom X').H i = 0 :=
  AbSh.Hom.ext (funext fun _ => Cx.Hom.zero_H i)

@[simp] lemma add_H (f g : X.Hom X') (i : ℤ) :
    (f+g).H i = f.H i + g.H i :=
  AbSh.Hom.ext (funext fun p => Cx.Hom.add_H (f.app p) (g.app p) i)

def HAdd (i : ℤ) : X.Hom X' →+ ((X.H i).Hom (X'.H i)) where
  toFun f := f.H i
  map_zero' := zero_H _
  map_add' _ _ := add_H ..

end Hom

section

variable [X.Scalar K]

@[implicit_reducible]
def cyclesSubmodule (W : Cx) [W.Scalar K] (i : ℤ) : Submodule K (W.E i) where
  __ := W.cycles i
  smul_mem' r _ hx := Cx.Cycle.smul r hx

instance scalarCycles : (X.cycles i).Scalar K where
  inst p := (inferInstance : Module K (cyclesSubmodule (K := K) (X.stalk p) i))
  map r := ((X.smulMap r).cycles i).map

instance scalarH : (X.H i).Scalar K where
  inst p := (inferInstance : Module K ((X.stalk p).H i))
  map r := ((X.smulMap r).H i).map

lemma linear_cyclesVal : (X.cyclesVal i).Linear K := fun _ _ _ => rfl

lemma linear_cyclesCl : (X.cyclesCl i).Linear K := by
  intro p r x
  rw [cyclesCl_apply, cyclesCl_apply, linear_cyclesVal]
  exact Cx.cl_smul r (X.cycle_cyclesVal i p x)

lemma Arrow.Semilinear.cycles [Y.Scalar L] {f : X.Arrow Y} (hf : f.Semilinear σ) (i : ℤ) :
    (f.cycles i).Semilinear σ :=
  fun p r x => Subtype.ext (hf p i r x.1)

lemma Arrow.Semilinear.H [Y.Scalar L] {f : X.Arrow Y} (hf : f.Semilinear σ) (i : ℤ) :
    (f.H i).Semilinear σ :=
  fun p => (hf p).H_smul

lemma Hom.Semilinear.cycles [X'.Scalar L] {f : X.Hom X'} (hf : f.Semilinear σ) (i : ℤ) :
    (f.cycles i).Semilinear σ := hf.arrow.cycles i

lemma Hom.Semilinear.H [X'.Scalar L] {f : X.Hom X'} (hf : f.Semilinear σ) (i : ℤ) :
    (f.H i).Semilinear σ := hf.arrow.H i

lemma Arrow.Linear.cycles [Y.Scalar K] {f : X.Arrow Y} (hf : f.Linear K) (i : ℤ) :
    (f.cycles i).Linear K := hf.semi.cycles i

lemma Arrow.Linear.H [Y.Scalar K] {f : X.Arrow Y} (hf : f.Linear K) (i : ℤ) :
    (f.H i).Linear K := hf.semi.H i

lemma Hom.Linear.cycles [X'.Scalar K] {f : X.Hom X'} (hf : f.Linear K) (i : ℤ) :
    (f.cycles i).Linear K := hf.semi.cycles i

lemma Hom.Linear.H [X'.Scalar K] {f : X.Hom X'} (hf : f.Linear K) (i : ℤ) :
    (f.H i).Linear K := hf.semi.H i

end

section

variable (X) (U : Sh S)

/-- Sections-cohomology to sheaf-cohomology-sections. -/
def toH (i : ℤ) : (X.sectionCx U).H i →+ (X.H i).SectionsOn U where
  toFun a := {
    app := fun p x => (X.sectionEval U p x).H i a
    map := by
      obtain ⟨s,hs,rfl⟩ := Cx.cl_surj a
      simp_rw [Cx.Hom.H_cl _ hs]
      exact fun _ _ ht => X.good_cl i (X.map_sectionEval s ht) (fun _ _ => hs.map _) }
  map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _)

lemma toH_app (i : ℤ) (a) (p x) :
    X.toH U i a p x = (X.sectionEval U p x).H i a := rfl

lemma toH_smul [X.Scalar K] (i : ℤ) (r : K) (a) :
    X.toH U i (r • a) = r • X.toH U i a :=
  Sheets.Hom.ext (funext fun p => funext fun x =>
    (X.sectionEval_linear U p x).H_smul r a)

end

variable {U : Sh S} {U' : Sh S} {V : Sh T}

lemma Arrow.toH_onSection (f : X.Arrow Y) (k : Sh.Piece f.base U V) (i : ℤ) (a) :
    Y.toH V i ((f.onSection k).H i a) = (f.H i).onSection k (X.toH U i a) := by
  refine Sheets.Hom.ext (funext fun p => funext fun x => ?_)
  rw [toH_app, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, eval_onSection, Cx.Hom.comp_H]
  rfl

lemma Hom.toH_onSection (f : X.Hom X') (U : Sh S) (i : ℤ) (a) :
    X'.toH U i ((f.onSection U).H i a) = (f.H i).onSection U (X.toH U i a) :=
  f.arrow.toH_onSection (.id _) i a

lemma toH_res (k : U'.Hom U) (i : ℤ) (a) :
    X.toH U' i ((X.res k).H i a) = (X.H i).res k (X.toH U i a) := by
  refine Sheets.Hom.ext (funext fun p => funext fun x => ?_)
  rw [toH_app, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rfl

end OAI.NumberTheory.Transcendence.CxSh
