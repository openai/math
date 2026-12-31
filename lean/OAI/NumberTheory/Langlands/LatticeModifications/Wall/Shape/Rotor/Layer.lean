module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rotor

/-!
# Reindexing layers along any rotor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open _root_.CategoryTheory AG Space
variable {R : Roster} {S : Shape R} (r : S.Rotor)

lemma allowed {A : R.Alg} {t : R.Coord A} {q : S.inputs A}
    (h : Allowed t q) : Allowed t (r.input.app q) := by
  intro B f e
  rw [← r.input.naturality, h f e, input_zero]

variable (O : Layer S)

lemma pull_base {A} (q : r.dst.inputs A) (a : r.dst.Actor O.level A)
    (x : O.space A) (h : a.Fits q) (hq : Allowed (O.t.app x) q) :
    let f := (r.matrix _).app
    let g := fun z => f (O.base.app z)
    g (O.lift _ _ x (r.symm.fits_actor h (g x)) (r.symm.allowed hq)) =
      h.act (g x) := by
  dsimp
  erw [O.base_lift]
  let y := (r.matrix _).app (O.base.app x)
  have e : (r.symm.fits_actor h y).act (O.base.app x) =
      (r.symm.matrix _).app (h.act y) := by
    rw [r.symm.matrix_act, show (r.symm.matrix _).app y = O.base.app x from r.matrix_left ..]
  rw [e, r.matrix_right]

def layer : Layer r.dst where
  level := O.level
  space := O.space
  t := O.t
  base := O.base ≫ r.matrix _
  lift _ _ x h hq := O.lift _ _ x (r.symm.fits_actor h ((r.matrix _).app (O.base.app x)))
    (r.symm.allowed hq)
  t_lift _ _ _ _ _ := O.t_lift ..
  base_lift := r.pull_base O
  map_lift f q a x h hq := by
    erw [O.map_lift]
    exact O.lift_congr ((r.symm.input.naturality f _).symm)
      (by rw [O.base.naturality, (r.matrix _).naturality, r.symm.actor_map]) rfl
  lift_one _ _ hq := (O.lift_congr rfl (r.symm.actor_one _) rfl).trans
    (O.lift_one _ _ (r.symm.allowed hq))
  lift_mul q a b x ha hb hq := by
    let y := (r.matrix _).app (O.base.app x)
    refine (O.lift_congr rfl (r.symm.actor_mul hb _) rfl).trans
      ((O.lift_mul _ _ _ x (r.symm.fits_actor ha (hb.act y))
        (r.symm.fits_actor hb y) (r.symm.allowed hq)).trans
        (O.lift_congr rfl ?_ rfl))
    exact congrArg (fun z => r.symm.actor z a) (Eq.symm (r.pull_base O q b x hb hq))

lemma layer_lift {A} (q : S.inputs A) (a : S.Actor O.level A) (x : O.space A)
    (h : a.Fits q) (hq : Allowed (O.t.app x) q) :
    (r.layer O).lift (r.input.app q) (r.actor (O.base.app x) a) x (r.fits_actor h _) (r.allowed hq)
      = O.lift q a x h hq :=
  O.lift_congr (r.input_left q) (r.actor_left ..) rfl

private lemma etale_tail {X Y Z : Space R.k} {f : X ⟶ Y}
    (h : Etale f) (g : Y ≅ Z) : Etale (f ≫ g.hom) := by
  have sq : IsPullback (𝟙 _) (f ≫ g.hom) f g.inv :=
    .of_horiz_isIso ⟨by simp⟩
  exact ⟨Relative.base h.representable sq, h.charts.base sq⟩

lemma layer_valid (h : O.Valid) : (r.layer O).Valid := by
  let g : R.line ×ₛ S.atlas O.level ≅ R.line ×ₛ r.dst.atlas O.level := {
    hom := prod.map (𝟙 _) (r.matrix _)
    inv := prod.map (𝟙 _) (r.symm.matrix _)
    hom_inv_id := hom_ext fun _ _ => Prod.ext rfl (r.matrix_left ..)
    inv_hom_id := hom_ext fun _ _ => Prod.ext rfl (r.matrix_right ..)
  }
  refine ⟨h.charted, fun _ _ hu => etale_tail (h.etale hu) g, ?_⟩
  change IsoAbove (O.forget ≫ g.hom) (ptMap (prod.fst ..) ⁻¹' R.generic)
  have : IsIso g.hom := ⟨g.inv, g.hom_inv_id, g.inv_hom_id⟩
  refine IsoAbove.comp (h.iso.mono ?_) (.of_isIso _ _)
  intro x hx
  change ptMap (prod.fst ..) (ptMap g.hom x) ∈ R.generic at hx
  rw [← ptMap_comp] at hx
  exact hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
