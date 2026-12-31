module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare
import OAI.NumberTheory.Langlands.FunctorExt
import Mathlib.Tactic.Choose

/-!
# Strictly lifting a tensor functor

Lifting criteria along a faithful tensor functor, assuming capture of
individual tokens. The lift is on the nose (no conjugating isomorphisms).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.TFun
open scoped Ac

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E] {G : TFun D E}

private theorem down (hG : G.Faithful) {X Y : D} {X' Y' : E}
    {a : G.Frame X X'} {b : G.Frame Y Y'} {f g : Mor X Y} {p q : Mor X' Y'}
    (hf : a.Lifts b f p) (hg : a.Lifts b g q) (h : p = q) : f = g := by
  apply hG
  have e : a.iso.hom ≫ₐ G.map f = a.iso.hom ≫ₐ G.map g := by rw [hf.eq, hg.eq, h]
  simpa using congrArg (a.iso.inv ≫ₐ ·) e

private theorem mult {X Y Z : D} (m : IsoA (X ⊗ₒ Y) Z) :
    ((Frame.refl G X).tensor (Frame.refl G Y)).Lifts (Frame.refl G Z) m.hom
      ((G.mul X Y).hom ≫ₐ G.map m.hom) := by
  simp [Frame.Lifts, Frame.tensor, Frame.refl, IsoA.tensor]

private theorem unLift {X : D} (u : IsoA (tUnit D) X) :
    (Frame.unit G).Lifts (Frame.refl G X) u.hom
      (G.unit.hom ≫ₐ G.map u.hom) := by
  simp [Frame.Lifts, Frame.unit, Frame.refl]

/-- Strictly lift F along faithful G if

* every F-object is in range,
* designated arrows, mul isos and unit isos at any objects in range lift,
* F's arrow images, mul isos and unit iso are designated.

The predicates say which data at all objects are designated, allowing the
criterion to only require quantification over lifts and F-objects separately. -/
theorem strict_lift (hG : G.Faithful) (F : TFun C E)
    (ar : ∀ {X Y : E}, Mor X Y → Prop)
    (mu : ∀ {X Y Z : E}, IsoA (X ⊗ₒ Y) Z → Prop)
    (un : ∀ {X : E}, IsoA (tUnit E) X → Prop)
    (ho : ∀ X, ∃ y, G y = F X)
    (liftA : ∀ {X Y} (f : Mor (G X) (G Y)), ar f → ∃ g, G.map g = f)
    (liftM : ∀ {X Y Z} (i : IsoA (G X ⊗ₒ G Y) (G Z)),
      mu i → ∃ j, (G.mul X Y).trans (G.iso j) = i)
    (liftU : ∀ {X} (i : IsoA (tUnit E) (G X)),
      un i → ∃ j, G.unit.trans (G.iso j) = i)
    (ha : ∀ {X Y} (f : Mor X Y), ar (F.map f))
    (hm : ∀ X Y, mu (F.mul X Y))
    (hu : un F.unit) :
    ∃ K : TFun C D, K.seq G = F := by
  choose obj eo using ho
  obtain ⟨⟨⟨o, f, e, c, a⟩, m, n, s, b⟩, u, l, r⟩ := F
  change ∀ X, G (obj X) = o X at eo
  cases funext eo
  choose F hF using fun X Y (g : Mor X Y) => liftA (f g) (ha g)
  choose M hM using fun X Y => liftM (m X Y) (hm X Y)
  obtain ⟨U, hU⟩ := liftU u hu
  let q (X) := Frame.refl G (obj X)
  have g {X Y} (z : Mor X Y) : (q X).Lifts (q Y) (F X Y z) (f z) :=
    (hF ..) ▸ Frame.lifts_refl G (F X Y z)
  have t X Y :
      ((q X).tensor (q Y)).Lifts (q _) (M X Y).hom (m X Y).hom := by
    rw [← hM]; exact mult _
  have d : (Frame.unit G).Lifts (q _) U.hom u.hom := by rw [← hU]; exact unLift _
  have e' (X) := (q X).lifts_aid
  let K : TFun C D := {
    obj := obj
    map := fun {X Y} => F X Y
    mul := M
    unit := U
    map_aid X := down hG (g _) (e' X) (e X)
    map_seq x y := down hG (g _) ((g x).seq (g y)) (c x y)
    map_add x y := down hG (g _) ((g x).add (g y)) (a x y)
    mul_nat x y := down hG (((g x).tensor (g y)).seq (t ..)) ((t ..).seq (g _)) (n x y)
    assoc X Y Z := down hG
      (((t X Y).tensor (e' Z)).seq ((t ..).seq (g _)))
      (((q X).lifts_tAssoc (q Y) (q Z)).seq (((e' X).tensor (t Y Z)).seq (t ..)))
      (s X Y Z)
    braid X Y := down hG ((t X Y).seq (g _)) (((q X).lifts_tBraid (q Y)).seq (t ..)) (b X Y)
    lunit X := down hG ((d.tensor (e' X)).seq ((t ..).seq (g _))) (q X).lifts_tLUnit (l X)
    runit X := down hG (((e' X).tensor d).seq ((t ..).seq (g _))) (q X).lifts_tRUnit (r X)
  }
  refine ⟨K, hext (fun _ => rfl) (fun {_ _} x => heq_of_eq (hF _ _ x))
    (fun X Y => heq_of_eq (hM X Y)) (heq_of_eq hU)⟩

/-- Lift a monoidal natural isomorphism along a faithful functor, if
the individual components lift. -/
theorem lift_ti (hG : G.Faithful) {F H : TFun C D} (j : TI (F.seq G) (H.seq G))
    (lift : ∀ X, ∃ t : IsoA (F X) (H X), G.iso t = j.app X) :
    ∃ i : TI F H, ∀ X, G.iso (i.app X) = j.app X := by
  choose t ht using lift
  have w (X) : (Frame.refl G (F X)).Lifts (Frame.refl G (H X))
      (t X).hom (j.app X).hom := by rw [← ht]; exact Frame.lifts_refl ..
  exact ⟨{
    app := t
    natural := fun f => down hG
      ((Frame.lifts_refl G (F.map f)).seq (w _))
      ((w _).seq (Frame.lifts_refl G (H.map f))) (j.natural f)
    mul := fun X Y => down hG ((mult _).seq (w _))
      (((w X).tensor (w Y)).seq (mult _)) (j.mul X Y)
    unit := down hG ((unLift _).seq (w _)) (unLift _) j.unit
  }, ht⟩

end OAI.NumberTheory.Langlands.TFun
