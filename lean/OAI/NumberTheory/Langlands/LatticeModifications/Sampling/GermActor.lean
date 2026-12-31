module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Actor equalities through an ultrafilter -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall Shape AG UFrame Filter CategoryTheory

variable {R : Roster} {A B : R.Alg} [PerfectRing B R.p]
    {l : ℕ∞} {I : Type} {U : UFrame I} (f : U.up A ⟶ B)

lemma jet_germ {x y : R.Jet l (PowAlg I A)}
    (h : ∀ᶠ i in U.f, R.jetMap l (proj _ i) x = R.jetMap l (proj _ i) y) :
    R.jetMap l (U.ult _ ≫ f) x = R.jetMap l (U.ult _ ≫ f) y := by
  apply JetRing.ext
  intro j hj
  rw [Ground.jetMap, JetRing.coeff_map,JetRing.coeff_map]
  apply (ConcreteCategory.bijective_of_isIso (core.proj R.p _)).injective
  refine (ConcreteCategory.congr_hom (core.map_proj R.p _) _).trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (core.map_proj R.p _) _).symm)
  refine congrArg f (U.cls_eq.mpr ?_)
  filter_upwards [h] with i e
  have g := congrArg (fun a => JetRing.coeff a j hj) e
  simp only [Ground.jetMap,JetRing.coeff_map] at g
  exact (ConcreteCategory.congr_hom (core.map_proj R.p (proj A i)) _).symm.trans (
    (congrArg (core.proj R.p _) g).trans (ConcreteCategory.congr_hom (core.map_proj R.p _) _))


lemma gauge_germ {n : ℕ} {E : Type} {x y : Gauge n E (R.Jet l (PowAlg I A))}
    (h : ∀ᶠ i in U.f,
      Gauge.map (R.jetMap l (proj _ i)) x = Gauge.map (R.jetMap l (proj _ i)) y) :
    Gauge.map (R.jetMap l (U.ult _ ≫ f)) x = Gauge.map (R.jetMap l (U.ult _ ≫ f)) y :=
  Gauge.matrix_injective (funext fun e => Matrix.ext fun j k =>
    jet_germ f (h.mono fun _ t => congrArg (fun z => Gauge.matrix z e j k) t))

lemma actor_germ {S : Shape R} {x y : S.Actor l (PowAlg I A)}
    (h : ∀ᶠ i in U.f, Actor.map (proj _ i) x = Actor.map (proj _ i) y) :
    Actor.map (U.ult _ ≫ f) x = Actor.map (U.ult _ ≫ f) y := by
  funext j
  refine Prod.ext (funext fun k => Prod.ext (gauge_germ f ?_) (gauge_germ f ?_)) (gauge_germ f ?_)
  · exact h.mono fun _ e => congrArg (fun a => ((a j).1 k).1) e
  · exact h.mono fun _ e => congrArg (fun a => ((a j).1 k).2) e
  · exact h.mono fun _ e => congrArg (fun a => (a j).2) e

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
