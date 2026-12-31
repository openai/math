module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.League
public import OAI.NumberTheory.Langlands.DG.Db.IntegerProjective
public import OAI.NumberTheory.Langlands.Price.HeartCost
public import OAI.NumberTheory.Langlands.Price.Hrank
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.Price.RCost
public import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh

/-!
# Deficit and bill on a discrete year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Db

variable {C : TriCat.{0}}

def base : ℝ := -1 / 2

def debt (P : Price C) {X Y : C} (f : X ⟶ Y) := P.r base Y - P.rk base f

lemma debt_H (P : Price C) {X Y : C} (f : X ⟶ Y) :
    debt P (P.Hmap base f).unheart = debt P f := by
  unfold debt
  rw [← P.sine_rk, P.sine_rk_Hmap, ← P.sine_eq_r, P.sine_H]

lemma debt_square (P : Price C) {X Y X' Y' : C} (a : X ≅ X') (b : Y ≅ Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : f ≫ b.hom = a.hom ≫ g) :
    debt P f = debt P g := by
  unfold debt
  rw [P.r_iso base b, ← P.rk_comp_iso base f b.hom, h, P.rk_iso_comp]

lemma debt_cone (P : Price C) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : C.tri f g) : debt P f = P.rk base g := by
  unfold debt; rw [← P.rk_add base t]; ring

lemma debt_fills (P : Price C) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : C.tri f g) (x : P.High base X) :
    debt P f = P.r base Z :=
  (debt_cone P t).trans (P.rk_epi_of_high t x)

lemma debt_le (P : Price C) {X Y : C} (f : X ⟶ Y) : debt P f ≤ P.cost f := by
  obtain ⟨Z,_,t⟩ := C.cone f
  rw [debt_cone P t, P.cost_eq t]
  exact (P.rk_le_target _ _).trans (P.r_le_mass _ _)

variable [Db.Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]

lemma up_r (X : A) : (price A).r base ((up A).obj X) = len A X :=
  ((price A).sine_eq_r base (unit A X)).symm.trans
    (((integral A).sine_iHeart _).trans (up_mass A X))

lemma debt_up {X Y : A} (f : Mor X Y) :
    debt (price A) ((up A).map f) = miss f := by
  let := (integral A).iMeasured
  unfold debt miss
  rw [up_r]
  exact congrArg (_ - ·) (((price A).sine_rk base ((unit A).map f)).symm.trans
    (AF.scales_one_iff_rk.mp (unit_scales A) f))

lemma cost_up {X Y : A} (f : Mor X Y) :
    (price A).cost ((up A).map f) = bill f := by
  refine (Price.cost_heart_len (unit_exact A) _ (up_mass A) f).trans ?_
  unfold bill miss
  unfold Length.rk Length.sb
  linarith only [(len A).add f.range.short]

abbrev Rep (X : A) (Y : (Db A).Obj) :=
  (up A).obj X ≅ ((price A).H base Y).1

lemma repres (Y : (Db A).Obj) : ∃ X, Nonempty (Rep X Y) := by
  obtain ⟨X,⟨i⟩⟩ := (unit_equiv A).essSurj ((price A).H base Y)
  exact ⟨X,⟨i.unheart⟩⟩

def itself (X : A) : Rep X ((up A).obj X) :=
  ((price A).Hiso base (unit A X)).unheart

lemma rep_len {X : A} {Y} (r : Rep X Y) :
    len A X = (price A).r base Y := by
  rw [← up_r, (price A).r_iso _ r, ← (price A).sine_eq_r, (price A).sine_H]

def Back {X Y : A} {V W} (r : Rep X V) (s : Rep Y W) (f : Mor X Y) (g : V ⟶ W) :=
  (up A).map f ≫ s.hom = r.hom ≫ ((price A).Hmap base g).unheart

lemma debt_back {X Y : A} {V W} {r : Rep X V} {s : Rep Y W} {f : Mor X Y} {g : V ⟶ W}
    (b : Back r s f g) : debt (price A) g = miss f := by
  rw [← debt_H, ← debt_up]
  symm; exact debt_square (price A) r s b

lemma lift_back {X Y : A} (h : Lifts X) {W} (s : Rep Y W) (f : Mor X Y) :
    ∃ g, Back (itself X) s f g := by
  obtain ⟨g,hg⟩ := ((projective h).probe W).2
    (Mor.heart ((itself X).inv ≫ (up A).map f ≫ s.hom))
  refine ⟨g,?_⟩
  unfold Back
  rw [← Iso.inv_comp_eq]
  exact congrArg Mor.unheart hg.symm

variable {B : Ac.{0}} [QLinear B] [Abel B] [Measured B]
variable {e : AF A B} {F : (Db A).Obj ⥤ (Db B).Obj}

structure Print (e : AF A B) (F : (Db A).Obj ⥤ (Db B).Obj) where
  t : (price A).TExact base (price B).toCuts base F
  read (X) : (up B).obj (e X) ≅ F.obj ((up A).obj X)
  nat {X Y} (f : Mor X Y) :
    (up B).map (e.map f) ≫ (read Y).hom = (read X).hom ≫ F.map ((up A).map f)

def Print.rep (p : Print e F) {X : A} {V} (r : Rep X V) :
    Rep (e X) (F.obj V) :=
  p.read X ≪≫ F.mapIso r ≪≫ p.t.atH V

lemma Print.up_mass (p : Print e F) (X : A) :
    (price B).mass (F.obj ((Db.up A).obj X)) = len B (e X) :=
  ((price B).mass_iso (p.read X).symm).trans (Db.up_mass ..)

lemma Print.back (p : Print e F)
    {X Y : A} {V W} {r : Rep X V} {s : Rep Y W} {f : Mor X Y} {g : V ⟶ W}
    (b : Back r s f g) :
    Back (p.rep r) (p.rep s) (e.map f) (F.map g) := by
  simp only [Back, Print.rep, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← Category.assoc, p.nat f, Category.assoc, ← Category.assoc (F.map _),
    ← F.map_comp, b, F.map_comp, Category.assoc, p.t.atH_nat]

lemma Print.signal {d : AF A B} {G} (p : Print e F) (q : Print d G)
    {X : A} {V} (r : Rep X V) (f : Mor (e X) (d X)) (u : F ⟶ G)
    (h : (up B).map f ≫ (q.read X).hom = (p.read X).hom ≫ u.app _) :
    miss f ≤ (price B).cost (u.app V) := by
  have k : Back (p.rep r) (q.rep r) f (u.app V) := by
    simp only [Back, Print.rep, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← Category.assoc, h, Category.assoc,
      ← u.naturality_assoc, p.t.atH_trans q.t u]
  exact (debt_back k).symm.le.trans (debt_le ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
