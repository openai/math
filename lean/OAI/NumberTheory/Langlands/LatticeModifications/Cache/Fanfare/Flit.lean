module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.Order.Filter.CountableInter

/-! # Jitter comparison on positive diagrams -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open CategoryTheory Filter

/-- An actor endomorphism with a pointwise isomorphism
from the identity which is asymptotically natural. -/
structure Flit {I : Type*} (d : Filter I) (X : Type*) [Category* X] where
  a : X ⥤ X
  g : a ⟶ a
  χ : I → ∀ x, x ≅ a.obj x
  nat {x y} (f : x ⟶ y) :
    ∀ᶠ i in d, f ≫ (χ i y).hom = (χ i x).hom ≫ a.map f

namespace Flit

variable {I : Type*} {d : Filter I}
  {X Y : Type*} [Category* X] [Category* Y]
variable (p : Flit d X) (q : Flit d Y)

/-- Disable the actor endomorphism to compare two different jitter samples. -/
abbrev step : Bool → (p.a ⟶ p.a)
  | false => 𝟙 _
  | true => p.g

/-- Scalar at a point, from probing the actor with two jitters. -/
def ratio (x : X) (i j : I) (b : Bool) : x ⟶ x :=
  (p.χ i x).hom ≫ (p.step b).app x ≫ (p.χ j x).inv

theorem ratio_natural {x y} (f : x ⟶ y) :
    ∀ᶠ i in d, ∀ᶠ j in d, ∀ b, p.ratio x i j b ≫ f = f ≫ p.ratio y i j b := by
  filter_upwards [p.nat f] with i hi
  filter_upwards [p.nat f] with j hj b
  apply (cancel_mono (p.χ j y).hom).mp
  simp only [ratio, Category.assoc, hj, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc f, hi, Category.assoc, NatTrans.naturality]

/-- Test for preservation of actors at an object by preservation of scalars. -/
def Rings (F : X ⥤ Y) (x : X) : Prop :=
  ∀ᶠ i in d, ∀ᶠ j in d, ∀ b, F.map (p.ratio x i j b) = q.ratio (F.obj x) i j b

/-- Enough to compute preservation under a convenient isomorphism. -/
theorem rings_iso {F : X ⥤ Y} {x : X} {y : Y} (e : F.obj x ≅ y)
    (h : ∀ᶠ i in d, ∀ᶠ j in d, ∀ b, F.map (p.ratio x i j b) ≫ e.hom =
      e.hom ≫ q.ratio y i j b) : p.Rings q F x := by
  filter_upwards [h, q.ratio_natural e.hom] with i hi ki
  filter_upwards [hi, ki] with j hj kj b
  exact (cancel_mono e.hom).mp ((hj b).trans (kj b).symm)

variable {p q} {F G : X ⥤ Y} {x : X}

/-- To test on the target of a row it suffices to test on the
source, given a mild joint epi criterion on a countable set. -/
theorem Rings.target [CountableInterFilter d]
    {M : Type*} (h : p.Rings q F x) (β : M → (F ⟶ G))
    (s : Set M) (hs : s.Countable)
    (hepi : ∀ (f g : G.obj x ⟶ G.obj x),
      (∀ m ∈ s, (β m).app x ≫ f = (β m).app x ≫ g) → f = g) :
    p.Rings q G x := by
  filter_upwards [h, (eventually_countable_ball hs).mpr
    fun m _ => q.ratio_natural ((β m).app x)] with i hi wi
  filter_upwards [hi, (eventually_countable_ball hs).mpr wi] with j hj wj b
  refine hepi _ _ fun m hm => ?_
  exact ((β m).naturality _).symm.trans
    ((congrArg (· ≫ _) (hj b)).trans (wj m hm b))

variable (p q F x)

/-- Candidate comparison isomorphism from two simultaneous jitters. -/
def chord (i : I) : F.obj (p.a.obj x) ≅ q.a.obj (F.obj x) :=
  F.mapIso (p.χ i x).symm ≪≫ q.χ i _

variable {p q F x}

theorem Rings.chord_step (h : p.Rings q F x) :
    ∀ᶠ i in d, ∀ᶠ j in d, ∀ b,
      F.map ((p.step b).app x) ≫ (p.chord q F x j).hom =
        (p.chord q F x i).hom ≫ (q.step b).app (F.obj x) := by
  filter_upwards [h] with i hi
  filter_upwards [hi] with j hj b
  have t := hj b
  simp only [ratio, Functor.map_comp] at t
  apply (cancel_epi (F.map (p.χ i x).hom)).mp
  simp only [chord, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← Category.assoc _ _ (q.χ j _).hom,
      ← Category.assoc _ _ (q.χ j _).hom, t]
  simp

section choose
variable [d.NeBot]

theorem Rings.exists_key (h : p.Rings q F x) :
    ∃ e : F.obj (p.a.obj x) ≅ q.a.obj (F.obj x),
      ∀ᶠ i in d, p.chord q F x i = e := by
  obtain ⟨i, hi⟩ := h.chord_step.exists
  refine ⟨p.chord q F x i, hi.mono fun j hj => Iso.ext ?_⟩
  -- stabilized chord at i
  simpa [step] using hj false

/-- Canonical stable comparison, defined where scalars match. -/
noncomputable def Rings.key (h : p.Rings q F x) :
    F.obj (p.a.obj x) ≅ q.a.obj (F.obj x) :=
  h.exists_key.choose

theorem Rings.eventually_key (h : p.Rings q F x) :
    ∀ᶠ i in d, p.chord q F x i = h.key :=
  h.exists_key.choose_spec

theorem Rings.key_g (h : p.Rings q F x) :
    F.map (p.g.app x) ≫ h.key.hom =
      h.key.hom ≫ q.g.app (F.obj x) := by
  obtain ⟨i, hi, k⟩ := (h.chord_step.and h.eventually_key).exists
  obtain ⟨j, hj, k'⟩ := (hi.and h.eventually_key).exists
  rw [k, k'] at hj
  exact hj true

theorem Rings.key_obj {x' : X} (h : p.Rings q F x) (h' : p.Rings q F x')
    (f : x ⟶ x') :
    F.map (p.a.map f) ≫ h'.key.hom =
      h.key.hom ≫ q.a.map (F.map f) := by
  obtain ⟨i, a, b, c, e⟩ := (h.eventually_key.and (h'.eventually_key.and
    ((p.nat f).and (q.nat (F.map f))))).exists
  rw [← a, ← b]
  simp only [chord, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  have d : p.a.map f ≫ (p.χ i x').inv = (p.χ i x).inv ≫ f := by
    rw [← cancel_epi (p.χ i x).hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← c]
    simp
  rw [← Category.assoc, ← F.map_comp, d, F.map_comp, Category.assoc, e]

theorem Rings.key_functor (h : p.Rings q F x) (h' : p.Rings q G x)
    (η : F ⟶ G) :
    η.app (p.a.obj x) ≫ h'.key.hom =
      h.key.hom ≫ q.a.map (η.app x) := by
  obtain ⟨i, a, b, c⟩ := (h.eventually_key.and
    (h'.eventually_key.and (q.nat (η.app x)))).exists
  rw [← a, ← b]
  simp only [chord, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← η.naturality_assoc, c]

end choose

end Flit
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
