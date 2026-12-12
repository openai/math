module

public import OAI.NumberTheory.Transcendence.Geo.Log.Analyzed
public import OAI.NumberTheory.Transcendence.Geo.Log.OmegaBC
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Katz.AbsBC
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth

/-!
# Absolute differentials: comparison also for plotted analytic germs

Using the analytic stalk calculation and bijectivity to plotted stalks
in the smooth case.
-/

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence

open Analytic HolRing Prelog

namespace Diff

section

variable {A B : Type*} [CommRing A] [CommRing B]
  [Algebra ℂ A] [Algebra ℂ B] [HolRing A] [HolRing B]

private lemma hol_exists_inverse (g : HolRing.Hom A B) (hg : Bijective g) :
    ∃ h : HolRing.Hom B A, LeftInverse h g ∧ LeftInverse g h := by
  let e := AlgEquiv.ofBijective g.toAlgHom hg
  have eg (x : B) : g (e.symm x) = x := e.apply_symm_apply x
  let h : HolRing.Hom B A :=
    { toAlgHom := e.symm
      value' x := (g.value_apply (e.symm x)).symm.trans (by rw [eg])
      op' f v := by
        change e.symm (HolRing.op f v) = HolRing.op f (fun i => e.symm (v i))
        exact hg.1 (by simp only [g.map_op, eg]) }
  exact ⟨h, e.symm_apply_apply, eg⟩

private lemma trivial_left_inverse (g : HolRing.Hom A B) (h : HolRing.Hom B A)
    (hg : LeftInverse h g) :
    LeftInverse (allows_hol h (trivHom (triv A) _)).omegaMap
      (allows_hol g (trivHom (triv B) _)).omegaMap := by
  let : RingHomCompTriple g.toAlgHom.toRingHom h.toAlgHom.toRingHom (RingHom.id A) :=
    ⟨RingHom.ext hg⟩
  have e : (allows_hol h (trivHom (triv A) _)).omegaMap.comp
      (allows_hol g (trivHom (triv B) _)).omegaMap = (LinearMap.id : _ →ₗ[A] _) := by
    refine triv_ext (fun x => ?_)
    rw [LinearMap.comp_apply, Allows.omegaMap_dx, Allows.omegaMap_dx, LinearMap.id_apply]
    exact congrArg _ (hg x)
  exact DFunLike.congr_fun e

public lemma OmegaBC.hol_triv (g : HolRing.Hom A B) (hg : Bijective g) :
    (hol (triv A)).OmegaBC (hol (triv B)) (trivHom _ g.toAlgHom.toRingHom) := by
  obtain ⟨h, l, r⟩ := hol_exists_inverse g hg
  refine ⟨allows_hol g _, IsBC.of_bijective _ hg.2 ?_⟩
  exact ⟨(trivial_left_inverse g h l).injective, (trivial_left_inverse h g r).surjective⟩

public lemma OmegaBC.hol_strict (g : HolRing.Hom A B) (hg : Bijective g)
    {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q g.toAlgHom.toRingHom} (h : φ.IsStrict) :
    (hol P).OmegaBC (hol Q) φ :=
  of_strict_image (hol_triv g hg) h (allows_hol g _) (fun _ => False.elim)

end

public lemma OmegaBC.anHol_triv {X S : Scheme.{0}} {π : X ⟶ S} {s : S.pt ℂ}
    [Smooth π] (x : π.An s) :
    (over (triv (X.Os x.1.support)) (π.mapOs x.1.support)).OmegaBC
      (hol (triv (HolOs x))) (trivHom _ ((π.anHolMap s).stalk x)) :=
  (hol_triv (π.anHolOs x) (π.bijective_anHolOs x)).comp
    (anOs x (φ := trivHom _ _) (.of_trivial _ (fun _ => isUnit_one.map (π.anOs x))
      (by intro; exact isUnit_one)))

end Diff

public lemma LogFam.Analyzed.omegaBC {S : Scheme.{0}} {s : S.pt ℂ}
    {A : LogFam (.units S)} [Smooth A.π.hom] (a : A.Analyzed s) (x : A.π.hom.An s) :
    (A.diff.stalk _).OmegaBC (a.space.diff.stalk x) (a.unit.stalk x) :=
  .of_strict_image (.anHol_triv x) (a.strict x) (a.comparison.allows x) (fun _ => False.elim)

end OAI.NumberTheory.Transcendence
