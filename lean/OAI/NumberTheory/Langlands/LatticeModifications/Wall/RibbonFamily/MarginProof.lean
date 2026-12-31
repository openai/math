module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Outlines
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.SheetProjection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RawTile

/-!
# Uniform margin for taxes

Treat the layer of a whole family as a sheet; its height (of ideal)
is invariant by the nudge field of a tax, so use the joint model.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily

open _root_.CategoryTheory Filter AG Space Layer Shape Crewed

variable {R : Roster} {S : Shape R} {l : ℕ}

private def toPlain (S : Shape R) (l : ℕ) :
    (Oplus S l).Map (plain S l) where
  e := 1
  le := le_rfl
  map := prod.snd
  t _ := (R.ram_one _).symm
  base _ := (S.forget_refl _).symm
  lift _ _ _ _ hq := (plain S l).lift_congr (hq := hq) rfl (Actor.lower_refl _).symm rfl

private def slice (x : S.atlas l R.home) :
    (plain S l).Map (Oplus S l) where
  e := 1
  le := le_rfl
  map := insertLeft x _
  t _ := (R.ram_one _).symm
  base _ := (S.forget_refl _).symm
  lift _ _ y h hq := (Oplus S l).lift_congr (x := (insertLeft x _).app y)
    (hq := hq) (ha := h) rfl (Actor.lower_refl _).symm rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma constant {Z : Set (Strip S l).Pt} {I}
    (h : Tax Z I) :
    Constant (VHeight.ofIdeal ((Oplus S l).param 0) I) := by
  intro A a _ _
  apply congrArg A.vIdeal
  have b := h.nudge a.src 0 a.actor (by rw [Trait.nudge_zero]; exact a.fits)
  simp only [Trait.nudge_zero] at b
  exact b

public theorem proveMargin (S : Shape R) [LandAPI S] [CrownAPI S]
    [ChartedAPI R.k] [CourtyardAPI R.k] [ChartedNormalizationAPI R.k] [AmpleAPI]
    [HeightIdealAPI R.k] [HeightModelAPI R.k] [ClimateAPI S]
    [GD.TileAPI R.k] [LiftAPI R.toGround] :
    Margin S := by
  filter_upwards [CrownAPI.eventually_gilded (S := S)] with l hl
  intro Z _ I h
  have v := S.plain_via_court l
  obtain ⟨s,g⟩ := projection (toPlain S l) v (hl v le_rfl) rfl rfl (prod.isPullback ..)
  have hv : (VHeight.ofIdeal ((Oplus S l).param 0) I).Verdant :=
    VHeight.ofIdeal_verdant s.clean.charted h.fg (by rw [h.vanishing]; exact Set.inter_subset_left)
  obtain ⟨r,hr,a⟩ := s.margin g hv (constant h) S.valid_principal
  exact ⟨r,hr,fun b _ m _ => a (slice (b.low l)) rfl m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily
