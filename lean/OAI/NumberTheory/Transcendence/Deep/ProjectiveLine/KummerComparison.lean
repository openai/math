module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Transgression
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer

/-!
# Kummer normalization on the multiplicative group

We prove that a natural cochain comparison from étale to Betti takes the
Kummer class to the class with positive loop value one, if we use the
standard root on both sides. This works without knowing that the comparison
is an isomorphism. We include the version with an arbitrary root.

Here the comparison data needed are isolated in `EtBettiOne`.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.Arrow.rg

variable {R : Type} [CommRing R] {n : ℕ}

/-- Natural map from étale to Betti in degree one which preserves jumps
with constant value. -/
structure EtBettiOne (s : (Sp R).pt ℂ) (n : ℕ) where
  comp (X : SchFT R) :
    Et.cohom (ZMod n) X.X 1 →+ Betti.cohom (ZMod n) (X.pt s) 1
  natural {X Y : SchFT R} (f : X ⟶ Y) (x) :
    comp X ((Et.pull _ f.hom).H 1 x) =
      (Betti.pull _ (f.an s)).H 1 (comp Y x)
  jump {X : SchFT R} {f t : X ⟶ X} {x a} :
    t ≫ f = f →
    Cx.HasJump (Et.pull (ZMod n) f.hom) (Et.pull _ t.hom)
      x (Et.constClass _ a) →
    Cx.HasJump (Betti.pull (ZMod n) (f.an s)) (Betti.pull _ (t.an s))
      (comp X x) (Betti.constClass _ a)

class EtBettiOneExists : Prop where
  nonempty {R : Type} [CommRing R] (s : (Sp R).pt ℂ) (n : ℕ) :
    Nonempty (EtBettiOne s n)

lemma KummerRoot.exp_sp (z : KummerRoot n R) (a : ZMod n) :
    z.sp.exp a = Sp.globalUnit (z.exp a) :=
  z.exp_map _ _

lemma KummerRoot.kummer_jump (z : KummerRoot n R) (a : ZMod n) :
    Cx.HasJump
      (Et.pull _ (Gm.powerMap R n).hom)
      (Et.pull _ (Gm.scaleMap (z.exp a)).hom)
      ((z.sp.pull (Gm R).π).kummer (Gm.coord R))
      (Et.constClass _ a) := by
  obtain ⟨k, hk, he⟩ := Cx.cl_surj ((z.sp.pull (Gm R).π).kummer (Gm.coord R))
  obtain ⟨b, hb, h⟩ := KummerRoot.primitive _ _ hk he _ _ (Gm.powerMap_coord R n).symm
  refine ⟨k, b, hk, he, hb, ?_⟩
  have w := congrArg SFT.Hom.hom (Gm.scaleMap_powerMap _ _ (z.exp_pow a))
  rw [SFT.comp_hom] at w
  rw [h _ w a (by
    rw [Gm.scaleMap_coord, ← pull_comp, (Gm.powerMap R n).over, exp_pull, exp_sp])]
  exact ⟨Et.cycle_aug a, Et.cl_aug a⟩

namespace EtBettiOne

variable {s : (Sp R).pt ℂ} (B : EtBettiOne s n)

lemma kummer_value (z : KummerRoot n R) (a : ZMod n)
    (ha : s.toRingHom (z.exp a) = Complex.exp (2 * Real.pi * Complex.I / n)) :
    Gm.bettiEquiv s (B.comp (Gm R) ((z.sp.pull (Gm R).π).kummer (Gm.coord R))) = a :=
  Gm.bettiEquiv_of_jump n z.pos.ne' _ ha
    (B.jump (Gm.scaleMap_powerMap _ _ (z.exp_pow a)) (z.kummer_jump a))

lemma kummer_standard (z : KummerRoot n R)
    (hz : s.toRingHom z.ζ = Complex.exp (2 * Real.pi * Complex.I / n)) :
    Gm.bettiEquiv s (B.comp (Gm R) ((z.sp.pull (Gm R).π).kummer (Gm.coord R))) = 1 :=
  B.kummer_value z 1 (by rwa [KummerRoot.exp_one])

end EtBettiOne
end OAI.NumberTheory.Transcendence
