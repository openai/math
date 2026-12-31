module

public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.PressMass
public import OAI.NumberTheory.Langlands.DG.Db.IntegerVehicle

/-!
# Year operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Db
open scoped ZeroObject

variable [Db.Law]
variable {A : Ac.{0}} [Abel A] [QLinear A] [Measured A]
variable {B : Ac.{0}} [Abel B] [QLinear B] [Measured B]

open Classical in
def op (e : AF A B) : (Db A ⇉ Db B).Obj :=
  if h : e.Exact then driveEnh e h else 0

variable {e d : AF A B}

omit [Measured A] in
lemma op_strict (h : e.Exact) :
    up A ⋙ (op e).h = e.cat ⋙ up B := by
  rw [op, dite_eq_left h]
  exact driveEnh_up _ _

def opUp (h : e.Exact) : e.cat ⋙ up B ≅ up A ⋙ (op e).h :=
  eqToIso (op_strict h).symm

def mark (h : e.Exact) : Print e (op e).h where
  read X := (opUp h).app X
  nat f := (opUp h).hom.naturality f
  t := tExact_realize (f := e.seq (unit B)) (op_strict h)

lemma op_nonneg (h : e.Exact) (k : d.Exact) (X Y : A) :
    (Db B).NoNeg ((op e).ob ((up A).obj X)) ((op d).ob ((up A).obj Y)) :=
  ((price B).noNeg_heart (unit B (e X)) (unit B (d Y))).of_iso
    ((mark h).read X) ((mark k).read Y)

lemma op_nn (h : e.Exact) (k : d.Exact) :
    (Db A ⇉ Db B).NoNeg (op e) (op d) :=
  (control _ _).noNeg (op_nonneg h k)

def Edge (h : e.Exact) (k : d.Exact) (g : AT e d) (u : op e ⟶ op d) :=
  ∀ X, (up B).map (g.app X) ≫ ((mark k).read X).hom =
    ((mark h).read X).hom ≫ atV u ((up A).obj X)

lemma edge (h : e.Exact) (k : d.Exact) (g : AT e d) :
    ∃ u, Edge h k g u := by
  obtain ⟨u,m⟩ := (control _ _).lift (op_nonneg h k) ((opUp h).inv ≫
    Functor.whiskerRight g.cat (up B) ≫ (opUp k).hom)
  refine ⟨u, fun X => ?_⟩
  rw [m]
  exact (Iso.hom_inv_id_assoc ((mark h).read X) _).symm

open Classical in
def opMap (g : AT e d) : op e ⟶ op d :=
  if t : e.Exact ∧ d.Exact then (edge t.1 t.2 g).choose else 0

lemma op_edge (h : e.Exact) (k : d.Exact) (g : AT e d) :
    Edge h k g (opMap g) := by
  rw [opMap, dite_eq_left (And.intro h k)]
  exact Exists.choose_spec _

omit [Law] in
lemma cost_square {C : TriCat.{0}} (P : Price C) {X Y W Z}
    {f : X ⟶ Y} {g : W ⟶ Z} {u : X ⟶ W} {v : Y ⟶ Z} [IsIso u] [IsIso v]
    (e : f ≫ v = u ≫ g) : P.cost f = P.cost g := by
  rw [← P.cost_comp_iso f v, e, P.cost_iso_comp]

lemma op_cost (h : e.Exact) (k : d.Exact) (g : AT e d) (X : A) :
    (price B).cost (atV (opMap g) ((up A).obj X)) = bill (g.app X) :=
  (cost_square (price B) (op_edge h k g X)).symm.trans (cost_up _)

lemma op_miss (h : e.Exact) (k : d.Exact) (g : AT e d)
    {X : A} {V} (r : Rep X V) :
    miss (g.app X) ≤ (price B).cost (atV (opMap g) V) :=
  (mark h).signal (mark k) r (g.app X) ((underlying _ _).map (opMap g))
    (op_edge h k g X)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
