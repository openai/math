module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Animator
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Dials

/-!
# Rounds of tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}


open Probe Month

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}

lemma per_arrow {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (F G : SubLine d s ⥤ C) [F.Additive] [G.Additive] {x y}
    (u : F.obj x ⟶ G.obj x) (v : F.obj y ⟶ G.obj y)
    (h : ∀ m, F.map (SubLine.edge x y m) ≫ v = u ≫ G.map (SubLine.edge x y m))
    (f : x ⟶ y) : F.map f ≫ v = u ≫ G.map f :=
  SubLine.by_edge ((Linear.rightComp ℚ _ v).comp (F.mapLinearMap ℚ))
    ((Linear.leftComp ℚ _ u).comp (G.mapLinearMap ℚ)) h f

/-- A patch of tests and natural transformations (at heart level). -/
structure Scores (U : UFrame I) (A B : I → Heart) (d : ι → ℕ) (s : Set (ι → ℚ)) where
  test : SubLine d s → Test A B
  jump (x y : SubLine d s) (m : Monom d x.level y.level) : Cue (test x) (test y)
  id x : ∀ᶠ i in U.f, ∀ X, (jump x x (.id d _) i).app X = aid _
  comp x y z m n : ∀ᶠ i in U.f, ∀ X,
    (jump x z (Monom.comp m n) i).app X = (jump x y m i).app X ≫ₐ (jump y z n i).app X
  paid x : Paid U (test x)

namespace Scores

variable (sht : Scores U A B d s)

@[instance_reducible] def band : SubLine d s ⥤ Month U A ⥤ Month U B :=
  SubLine.lift (fun x => read (sht.test x)) (fun x y m => wave (sht.jump x y m))
    (fun x => by
      ext X
      apply Month.ext
      rw [NatTrans.id_app]
      filter_upwards [ink_wave (sht.jump x x (.id d _)) X,ink_id ((read (sht.test x)).obj X),
        sht.id x] with i a b e
      rw [a,b,e]; rfl)
    (fun x y z m n => by
      ext X
      rw [NatTrans.comp_app]
      apply Month.ext
      filter_upwards [ink_wave (sht.jump x z (m.comp n)) X,
        ink_comp ((wave (sht.jump x y m)).app X) ((wave (sht.jump y z n)).app X),
        ink_wave (sht.jump x y m) X,ink_wave (sht.jump y z n) X,
        sht.comp x y z m n] with i a b c d e
      rw [a,b,c,d,e])

instance : sht.band.Additive := by unfold band; infer_instance

lemma band_edge (x y : SubLine d s) (m) :
    sht.band.map (SubLine.edge x y m) = wave (sht.jump x y m) :=
  SubLine.lift_edge ..

variable [Db.Law]

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


section

variable {P Q : Ac.{0}} [Abel P] [Abel Q] [QLinear P] [QLinear Q]
variable [Measured P] [Measured Q] {a b c : AF P Q}

lemma motion_id (p : a.Exact) (f : AT a a) (h : ∀ X, f.app X = aid _) :
    opMap f = 𝟙 _ := by
  apply (control _ _).ext (op_nonneg p p)
  intro X
  rw [atV_id, ← cancel_epi ((mark p).read X).hom, ← op_edge p p, h]
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact (congrArg (· ≫ _) ((up _).map_id _)).trans (Category.id_comp _)

lemma motion_seq (p : a.Exact) (q : b.Exact) (r : c.Exact)
    (f : AT a b) (g : AT b c) (k : AT a c) (h : ∀ X, k.app X = f.app X ≫ₐ g.app X) :
    opMap k = opMap f ≫ opMap g := by
  apply (control _ _).ext (op_nonneg p r)
  intro X
  rw [atV_comp, ← cancel_epi ((mark p).read X).hom,
    ← op_edge p r,h,← Category.assoc _ (atV _ _), ← op_edge p q,
    Category.assoc, ← op_edge q r, ← Category.assoc]
  exact congrArg (· ≫ _) ((up _).map_comp _ _)

end

@[instance_reducible] def beat : SubLine d s ⥤ (studio U A B).Obj :=
  SubLine.lift (fun x => script U (sht.test x)) (fun x y m => action U (sht.jump x y m))
    (fun x => by
      apply Stem.ext
      filter_upwards [year_action (U := U) (sht.jump x x (.id d _)),
        year_id (script U (sht.test x)), sht.id x,(sht.paid x).exact] with i a b h e
      rw [a,b]
      exact motion_id e _ h)
    (fun x y z m n => by
      apply Stem.ext
      filter_upwards [year_action (U := U) (sht.jump x z (m.comp n)),
        year_comp (action U (sht.jump x y m)) (action U (sht.jump y z n)),
        year_action (U := U) (sht.jump x y m),year_action (U := U) (sht.jump y z n),
        sht.comp x y z m n,(sht.paid x).exact,(sht.paid y).exact,(sht.paid z).exact]
        with i a b c d h p q r
      rw [a,b,c,d]
      exact motion_seq p q r _ _ _ h)

instance : sht.beat.Additive := by unfold beat; infer_instance

lemma beat_edge (x y : SubLine d s) (m) :
    sht.beat.map (SubLine.edge x y m) = action U (sht.jump x y m) :=
  SubLine.lift_edge ..

end Scores
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
