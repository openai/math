module
import OAI.NumberTheory.Langlands.Length.LengthBasic

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.RayCost

/-!
# Passing through a front
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Db

variable [Db.Law] {A : Ac.{0}} [QLinear A] [Abel A] [Measured A]

lemma front {X Y : A} {V W} (r : Rep X V) (s : Rep Y W) (g : V ⟶ W) :
    ∃ f, Back r s f g := by
  let m := r.hom ≫ ((price A).Hmap base g).unheart ≫ s.inv
  obtain ⟨f,e⟩ := (unit_equiv A).full (Mor.heart m)
  refine ⟨f,?_⟩
  unfold Back
  rw [show (up A).map f = m from congrArg Mor.unheart e]
  simp [m]

lemma Back.unique {X Y : A} {V W} {r : Rep X V} {s : Rep Y W}
    {g : V ⟶ W} {f f'} (h : Back r s f g) (k : Back r s f' g) :
    f = f' := by
  apply (unit_equiv A).faithful
  have e := (cancel_mono s.hom).mp (h.trans k.symm)
  exact congrArg Mor.heart e

lemma Back.seq {X Y Z : A} {U V W} {p : Rep X U} {q : Rep Y V} {r : Rep Z W}
    {f g a b} (h : Back p q f a) (k : Back q r g b) :
    Back p r (f ≫ₐ g) (a ≫ b) := by
  change (up A).map (f.cat ≫ g.cat) ≫ r.hom = _
  rw [Functor.map_comp, Category.assoc, k, ← Category.assoc, h,
    Cuts.Hmap_comp, Category.assoc]
  rfl

variable {B : Ac.{0}} [QLinear B] [Abel B] [Measured B]

lemma front_debt {X : A} {W} (r : Rep X W) {V} (g : V ⟶ W)
    {J : Type} [Finite J] (cell : J → A) (f : Mor (bipro cell) X)
    (h : ∀ j, ∃ a, Back (itself (cell j)) r (bipro.incl cell j ≫ₐ f) (a ≫ g))
    {e : AF A B} {F} (p : Print e F) :
    debt (price B) (F.map g) ≤ miss (e.map f) := by
  obtain ⟨Y,⟨q⟩⟩ := repres V
  obtain ⟨b,k⟩ := front q r g
  choose u hu using show ∀ j, ∃ u, u ≫ₐ b = bipro.incl cell j ≫ₐ f from by
    intro j
    obtain ⟨a,m⟩ := h j
    obtain ⟨v,n⟩ := front (itself _) q a
    exact ⟨v, (n.seq k).unique m⟩
  have eq : bipro.desc u ≫ₐ b = f := by
    apply bipro.ext_out; simp [← hu]
  rw [debt_back (p.back k), ← eq, AF.map_seq]
  exact sub_le_sub_left ((len B).rk_seq_le_right _ _) _

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
