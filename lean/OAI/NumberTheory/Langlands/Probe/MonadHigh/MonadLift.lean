module

public import OAI.NumberTheory.Langlands.Probe.TriSum
public import Mathlib.CategoryTheory.Adjunction.Basic
import OAI.NumberTheory.Langlands.Probe.SplitTelescope
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# An elementary cut descent lemma

Instead of invoking a derived monadic descent theorem, we directly descend
a cut triangle and orthogonality. Write `L ⊣ R`. Assume an extension-ideal
of candidate "high" objects stable under cones, suspension, and the monad.
Given an object with a cut after restriction `R Y`, such that
the high term belongs to this ideal, the low term is right-orthogonal
to this ideal, we can find a cut on `Y`. And if the restriction is high,
then `Y` itself is left-orthogonal to objects with restriction in the right
orthogonal (if `R` conservative).

Argument: Iteratively kill the unwanted high part `H` by attaching `L H`.
After restriction the resulting telescope is equivalent to the low part.

See `MonadHigh.lift`, `MonadHigh.orth`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v

open CategoryTheory Limits TriCat
open scoped ZeroObject

variable {C : TriCat.{u}} {D : TriCat.{v}}

/-- Closure properties of a class of high candidates in a descent argument. -/
structure MonadHigh (L : D ⥤ C) (R : C ⥤ D) (High : D → Prop) : Prop where
  cone ⦃X Y Z : D⦄ : D.ext X Y Z → High X → High Y → High Z
  susp ⦃X Y : D⦄ : D.susp X Y → High X → High Y
  monad ⦃X : D⦄ : High X → High (R.obj (L.obj X))

namespace MonadHigh

variable {L : D ⥤ C} {R : C ⥤ D} {High : D → Prop} {J : D} {Z : C}

private structure Stage (R : C ⥤ D) (High : D → Prop) (J : D) (Z : C) where
  Y : C
  H : D
  i : H ⟶ R.obj Y
  p : R.obj Y ⟶ J
  tri : D.tri i p
  high : High H
  test : Y ⟶ Z

private theorem step
    (h : MonadHigh L R High) (adj : L ⊣ R) (hex : Exact R)
    (hJ : ∀ X : D, High X → ∀ f : X ⟶ J, f = 0)
    (hZ : ∀ X : D, High X → ∀ f : X ⟶ R.obj Z, f = 0)
    (s : Stage R High J Z) :
    ∃ t : Stage R High J Z, ∃ f : s.Y ⟶ t.Y, ∃ q : J ⟶ R.obj t.Y,
      s.p ≫ q = R.map f ∧ q ≫ t.p = 𝟙 J ∧ f ≫ t.test = s.test := by
  let a := (adj.homEquiv s.H s.Y).symm s.i
  obtain ⟨Y', f, hf⟩ := C.cone a
  let η : s.H ⟶ R.obj (L.obj s.H) := adj.unit.app s.H
  have ha : η ≫ R.map a = s.i :=
    (adj.homEquiv_unit _ _ a).symm.trans (Equiv.apply_symm_apply _ _)
  obtain ⟨u, hu⟩ := hf.desc (k := s.test) (by
    apply (adj.homEquiv s.H Z).injective
    exact (hZ _ s.high _).trans (hZ _ s.high _).symm)
  -- i pulls the attaching map (after restriction) back to H
  have hh := h.monad s.high
  obtain ⟨b, hb⟩ := s.tri.lift (k := R.map a) (hJ _ hh _)
  obtain ⟨H', g, hg⟩ := D.cone b
  obtain ⟨i, p, hip, _, hp⟩ := hg.oct s.tri (by rw [hb]; exact hex hf)
  have hhigh := h.cone hg.ext hh s.high
  -- induced transition after restriction factors through the low term
  obtain ⟨q, hq⟩ := s.tri.desc (k := R.map f) (by
    rw [← ha, Category.assoc, (hex hf).comp, comp_zero])
  have hqp : q ≫ p = 𝟙 J := by
    obtain ⟨_, _, ht⟩ := D.cone s.p
    apply ht.desc_ext (hJ _ (h.susp (s.tri.susp ht) s.high))
    rw [← Category.assoc, hq, hp, Category.comp_id]
  exact ⟨⟨Y', H', i, p, hip, hhigh, u⟩, f, q, hq, hqp, hu⟩

private theorem run
    (h : MonadHigh L R High) (adj : L ⊣ R) (hex : Exact R) (hs : NatSumOver R)
    (hJ : ∀ X : D, High X → ∀ f : X ⟶ J, f = 0)
    (hZ : ∀ X : D, High X → ∀ f : X ⟶ R.obj Z, f = 0)
    (s : Stage R High J Z) :
    ∃ T : C, ∃ i : s.Y ⟶ T, ∃ e : R.obj T ≅ J,
      R.map i ≫ e.hom = s.p ∧ ∃ k : T ⟶ Z, i ≫ k = s.test := by
  choose next f q hp hq hu using step h adj hex hJ hZ
  let v : ℕ → Stage R High J Z := Nat.rec s (fun _ => next)
  obtain ⟨T, i, e, _, he, desc⟩ := hs.split_tel hex (X := fun n => (v n).Y)
    (fun n => f (v n)) (fun n => (v n).p) (fun n => q (v n))
    (fun n => hp (v n)) (fun n => hq (v n))
  obtain ⟨k, hk⟩ := desc (fun n => (v n).test) (fun n => hu (v n))
  exact ⟨T, i 0, e, he 0, k, hk 0⟩

theorem lift
    (h : MonadHigh L R High) (adj : L ⊣ R) (hex : Exact R) (hs : NatSumOver R)
    {Y : C} {H : D} (tri : D.ext H (R.obj Y) J)
    (hH : High H) (hJ : ∀ X : D, High X → ∀ f : X ⟶ J, f = 0) :
    ∃ A B : C, C.ext A Y B ∧ Nonempty (R.obj A ≅ H) ∧ Nonempty (R.obj B ≅ J) := by
  obtain ⟨i, p, ht⟩ := tri
  have hz := hex.isZero (isZero_zero C)
  obtain ⟨B, f, e, he, _⟩ := run h adj hex hs hJ (fun _ _ _ => hz.eq_of_tgt _ _)
    ⟨Y, H, i, p, ht, hH, 0⟩
  change R.map (f : Y ⟶ B) ≫ e.hom = p at he
  obtain ⟨A, g, hg⟩ := C.fiber (f : Y ⟶ B)
  have ht' : D.tri (R.map g) p := (hex hg).of_iso (.refl _) (.refl _) e (by simp)
    (he.trans (by simp))
  exact ⟨A, B, hg.ext, (ht'.fiber_iso ht).nonempty, ⟨e⟩⟩

theorem orth
    (h : MonadHigh L R High) (adj : L ⊣ R) (hex : Exact R) (hs : NatSumOver R)
    (hdet : ∀ X : C, IsZero (R.obj X) → IsZero X)
    {Y : C} (hY : High (R.obj Y)) (hZ : ∀ X : D, High X → ∀ f : X ⟶ R.obj Z, f = 0)
    (f : Y ⟶ Z) : f = 0 := by
  obtain ⟨T, i, e, _, k, hk⟩ := run h adj hex hs
    (fun _ _ _ => (isZero_zero D).eq_of_tgt _ _) hZ ⟨Y, _, _, _, D.id₁ _, hY, f⟩
  have hz := hdet T ((isZero_zero D).of_iso e)
  exact hk.symm.trans (by rw [hz.eq_of_src k 0, comp_zero])

end MonadHigh

end OAI.NumberTheory.Langlands.Probe
