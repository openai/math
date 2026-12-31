module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Blocker
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Front
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.AddBatch

/-!
# Combining hits into a low-cost first degree quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

variable {e : Test A B} {stock : Entries A → Prop}

open scoped ZeroObject

def Positive (X : (yard U A).Obj) : Prop :=
  ∀ᶠ i in U.f, (price _).High base (X i)

lemma positive_stack : Stack (C := (yard U A).triCat) Positive where
  zero := by
    filter_upwards [(zero_iff _).mp (Limits.isZero_zero (yard U A).Obj)] with i z
    exact (price _).high_zero _ z
  pair {X Y} x y := by
    filter_upwards [x,y,ext_year ((yard U A).triCat.biprod_tri X Y).ext] with i a b t
    exact (price _).high_ext t a b

lemma skiff_positive (X : Entries A) : Positive (skiff U X) :=
  Eventually.of_forall fun _ => (lands _ _).1

private lemma comb {J : Type} [Finite J] {X : Entries A} {W : (yard U A).Obj}
    (r : ∀ i, Rep (X i) (W i))
    (cell : J → Entries A) (g : ∀ j, skiff U (cell j) ⟶ W)
    {ε : ℝ} (h : ∀ᶠ i in U.f, ∃ f : Mor (bipro fun j => cell j i) (X i),
      miss ((e i).map f) ≤ ε ∧ ∀ j,
        Back (itself (cell j i)) (r i) (bipro.incl (fun k => cell k i) j ≫ₐ f) (year (g j) i))
    (p : Paid U e)
    {q : (yard U A).Obj → Prop} (stack : Stack (C := (yard U A).triCat) q)
    (c : ∀ j, q (skiff U (cell j))) :
    ∃ V Z, q V ∧ (yard U A).triCat.ext V W Z ∧
      ∀ᶠ i in U.f, (price _).r base (runTest e Z i) ≤ ε := by
  obtain ⟨V,a,⟨v,x⟩,k⟩ := (stack.and positive_stack).lift _
    (fun j => ⟨c j, skiff_positive _⟩) g
  choose b hb using k
  obtain ⟨Z,d,t⟩ := (yard U A).triCat.cone a
  refine ⟨V,Z,v,t.ext,?_⟩
  filter_upwards [h,p.exact,x,tri_year t,eventually_all.mpr
    (fun j => year_comp (b j) a)] with i m u high tri fac
  obtain ⟨f,miss,back⟩ := m
  refine le_trans (debt_fills _ ((mark u).t.exact tri)
    ((mark u).t.high high)).symm.le ?_
  refine (front_debt (r i) (year a i) _ f ?_ (mark u)).trans miss
  intro j
  exact ⟨year (b j) i, by erw [← fac j,hb]; exact back j⟩

lemma fling {X : Entries A} {W : (yard U A).Obj}
    (r : ∀ i, Rep (X i) (W i)) (p : Paid U e) {ε : ℝ}
    (hit : Hit U e stock X ε)
    (l : ∀ Y, stock Y → ∀ᶠ i in U.f, Lifts (Y i))
    {q : (yard U A).Obj → Prop} (st : Stack (C := (yard U A).triCat) q)
    (c : ∀ Y, stock Y → q (skiff U Y)) :
    ∃ V Z, q V ∧ (yard U A).triCat.ext V W Z ∧
      ∀ᶠ i in U.f, (price _).r base (runTest e Z i) ≤ ε := by
  classical
  obtain ⟨J,fin,cell,s,h⟩ := hit
  let f i : Mor (bipro fun j => cell j i) (X i) :=
    if k : ∃ f : Mor (bipro fun j => cell j i) (X i), miss ((e i).map f) ≤ ε then
      k.choose else 0
  choose g hg using fun j => packs (skiff U (cell j)) W
    (fun i => Back (itself (cell j i)) (r i) (bipro.incl (fun k => cell k i) j ≫ₐ f i))
    ((l _ (s j)).mono fun i b => lift_back b (r i) _)
  refine comb r cell g ?_ p st (fun j => c _ (s j))
  filter_upwards [h,eventually_all.mpr hg] with i k back
  exact ⟨f i, by rw [show f i = _ from dite_eq_left k]; exact k.choose_spec, back⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
