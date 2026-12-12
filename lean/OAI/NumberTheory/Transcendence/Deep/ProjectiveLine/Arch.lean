module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerComparison
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-! # Kummer comparison in Arch.EB

Positive normalization theorem (`Arch.EB_kummer_standard`) and degree-one
étale-to-Betti comparison input to étale projective line formula.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
namespace Arch

variable [ZigComparison]
variable {R : Type} [CommRing R] {n : ℕ}

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H

open Betti in
lemma EB_hasJump {S : Scheme.{0}} {A : Type} [AddCommGroup A]
    {X : SFT S} {f t : X ⟶ X} (w : t ≫ f = f) {x y}
    (h : Cx.HasJump (Et.pull A f.hom) (Et.pull _ t.hom) x y) (s : S.pt ℂ) :
    Cx.HasJump (pull A (f.an s)) (pull _ (t.an s))
      (EB X.π s A 1 x) (EB X.π s A 0 y) := by
  let z (g : X ⟶ X) := (TopCat.ofHom (g.an s)).op
  have hz : z f ≫ z t = z f := by
    have : z f ≫ z t = z (t ≫ f) := by dsimp only [z]; rw [SFT.comp_an]; rfl
    rwa [w] at this
  refine (Cx.hasJump_map_iff _ (ZigComparison.zig X s A)
    ((toMiddle A).naturality (z f)) ((toMiddle A).naturality (z t))
    (((cochains A).map_comp _ _).symm.trans (congrArg _ hz))
    (((middle A).map_comp _ _).symm.trans (congrArg _ hz))).mp ?_
  have h₁ := zig_EB X s x
  have h₀ := zig_EB X s y
  unfold ClassZig at h₁ h₀
  rw [h₁, h₀]
  refine Cx.HasJump.map ?_ _ ((constToMiddle A).naturality (z f)) ((constToMiddle A).naturality (z t))
  exact h.map _
    (relCompare_pull _ _ s s A f.hom (f.an s) (fun _ => rfl)).symm
    (relCompare_pull _ _ s s A t.hom (t.an s) (fun _ => rfl)).symm

variable [EtaleAnFacts]

private def data (s : (Sp R).pt ℂ) (n : ℕ) : EtBettiOne s n where
  comp X := EB X.π s _ _
  natural f x := EB_pull f s x
  jump {X _ _ _ a} w h := (EB_constClass X s a ▸ EB_hasJump w h s :
    Cx.HasJump _ _ _ (Betti.constClass (X.pt s) a))

lemma EB_kummer_value (s : (Sp R).pt ℂ) (z : KummerRoot n R) (a : ZMod n)
    (ha : s.toRingHom (z.exp a) = Complex.exp (2 * Real.pi * Complex.I / n)) :
    Gm.bettiEquiv s (EB (Gm R).π s _ 1 ((z.sp.pull (Gm R).π).kummer (Gm.coord R))) = a :=
  (data s n).kummer_value z a ha

lemma EB_kummer_standard (s : (Sp R).pt ℂ) (z : KummerRoot n R)
    (hz : s.toRingHom z.ζ = Complex.exp (2 * Real.pi * Complex.I / n)) :
    Gm.bettiEquiv s (EB (Gm R).π s _ 1 ((z.sp.pull (Gm R).π).kummer (Gm.coord R))) = 1 :=
  (data s n).kummer_standard z hz

end Arch

theorem EtBettiOneExists.assemblyStep [EtaleAnFacts] [ZigComparison] : EtBettiOneExists where
  nonempty s n := ⟨Arch.data s n⟩

end OAI.NumberTheory.Transcendence
