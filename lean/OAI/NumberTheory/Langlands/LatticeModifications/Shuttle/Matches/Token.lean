module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.DG.Db.IntegerStep

/-!
# A mint of annual entries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]
-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [BUP.Law] [U.CI]

open Month

abbrev core (A : I → Heart) := fun i => (A i).C

local notation "R" => U.ranked (core A)
local notation "b" => harbor U A

@[instance_reducible] def token (U : UFrame I) (A : I → Heart) [U.CI] :
    Mint (PIT.glass U A) where
  metal := ⟨(harbor U A).sea, (harbor U A).price⟩
  lift := stepUnit U (core A)

theorem token_good : (token U A).Good 1 := by
  refine ⟨⟨step_integral U (core A), step_complete U (core A)⟩,
    (stepBend U (core A)).bridge_exact, one_pos, ?_⟩
  intro X
  let := (step_integral U (core A)).iMeasured
  exact ((step_integral U (core A)).iMeasured_length _).symm.trans
    ((step_scales U (core A)).len_mul X)

variable [RoofLaw]

abbrev flash (U : UFrame I) (A : I → Heart) [U.CI] :
    (PIT.glass U A).C ⥤ (harbor U A).sky.Obj :=
  (token U A).up ⋙ (harbor U A).arch.h

local notation "bend" => stepBend U (core A)

private def shade (X : (R).cat) :
    (flash U A).obj X ≅ (night U A).obj ⟨X.rep⟩ :=
  (b).arc.app ((bend).lift X)

set_option backward.isDefEq.respectTransparency.types false in
omit [BUP.Law] [U.CI] [RoofLaw] in
private lemma jot_lift (X Y : (R).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (seed U A).map (jot ⟨X.rep⟩ ⟨Y.rep⟩ f) =
    (b).cast.h.map ((bend).liftMap X Y f) := by
  let v := (bend).liftMap X Y f
  have ev : ∀ᶠ i in U.f, year ((b).cast.h.map v) i = ((b).standard.eval i).h.map v := by
    simp only [Bay.cast, BUP.eval, Strict.comp_h_map]
    exact year_project (l := U.f) ((b).standard.inc.h.map v)
  let x : Month U A := ⟨X.rep⟩
  let y : Month U A := ⟨Y.rep⟩
  change (seed U A).map (jot x y f) = (b).cast.h.map v
  apply Stem.ext
  filter_upwards [year_seed (jot x y f), ink_jot x y f, ev] with i a1 a2 a3
  exact (a1.trans (congrArg _ a2)).trans
    (a3.trans ((bend).eval_liftMap X Y f i)).symm

private lemma via_shade (X Y : (R).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (flash U A).map ((R).map X Y f) ≫ (shade Y).hom =
    (shade X).hom ≫ (night U A).map (jot _ _ f) := by
  let v := (bend).liftMap X Y f
  have w : (token U A).up.map ((R).map X Y f) =
      (b).standard.q.h.map v := (bend).bridge_map X Y f
  exact (congrArg (fun g => (b).arch.h.map g ≫ (shade Y).hom) w).trans <|
    ((b).arc.hom.naturality v).trans
      (congrArg (fun g => (shade X).hom ≫ (b).sail.h.map g) (jot_lift X Y f).symm)

omit [Db.Law] [BUP.Law] [RoofLaw] [U.CI] [Serre.Available] in
lemma Light.ok {X : Month U A} (x : Light X) : (R).ok X.val :=
  x

private def catIso {C : Ac.{0}} {X Y : C} (e : IsoA X Y) : X ≅ Y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

section
omit [Db.Law] [BUP.Law] [RoofLaw] [Serre.Available]
variable {C : Ac.{0}} {D : Type} [Category.{0} D]
private lemma scurry {X Y X' Y' : C} (F : C ⥤ D)
    {f : Mor X Y} {g : Mor X' Y'} {i : IsoA X X'} {j : IsoA Y Y'}
    {V W} {k : V ⟶ W} {x : F.obj X' ≅ V} {y : F.obj Y' ≅ W}
    (p : f ≫ₐ j.hom = i.hom ≫ₐ g) (q : F.map g ≫ y.hom = x.hom ≫ k) :
    F.map f ≫ (F.mapIso (catIso j) ≪≫ y).hom = (F.mapIso (catIso i) ≪≫ x).hom ≫ k := by
  change F.map f ≫ F.map j.hom ≫ y.hom = (F.map i.hom ≫ x.hom) ≫ k
  change (f ≫ j.hom : X ⟶ Y') = i.hom ≫ g at p
  rw [← F.map_comp_assoc, p, F.map_comp_assoc, q, Category.assoc]
end

variable {X Y : Month U A}

@[no_expose] def tint (x : Light X) :
    (flash U A).obj ((R).totalObj X.val) ≅ (night U A).obj X :=
  (flash U A).mapIso (catIso ((R).totalIso X.val x.ok)) ≪≫
    shade ((R).obj X.val x.ok)

theorem tint_map (x : Light X) (y : Light Y) (f : ∀ i, Mor (X.val i) (Y.val i)) :
    (flash U A).map ((R).totalMap X.val Y.val f) ≫ (tint y).hom =
      (tint x).hom ≫ (night U A).map (jot X Y f) :=
  scurry (flash U A) ((R).totalMap_hom X.val Y.val x.ok y.ok f)
    (via_shade ((R).obj X.val x.ok) ((R).obj Y.val y.ok) f)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
