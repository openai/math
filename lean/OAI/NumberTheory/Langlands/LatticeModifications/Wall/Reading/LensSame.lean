module

import OAI.NumberTheory.Langlands.AG.Cup.Use

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensCone
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensReload
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
import OAI.NumberTheory.Langlands.AG.Cup.Factor

/-! The wing number is constant on an irreducible lens fibre.
No invariance assumption on the choice of wing coordinates is needed. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG _root_.CategoryTheory Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [RiseAPI R] [Steam R.k]
  {S : Shape R} [S.BedAPI] [S.Canvas]
  {O : Layer S} [NeZero O.level] (ho : O.Valid)
  {X : Space R.k} {H : GD X} {f : X ⟶ O.sp}
  (hx : Cup.Stage O.spAct.gd H f) (hd : DimLE X (S.overhead O.level))

include ho hx hd

private lemma sameScreen (c : ECy X (S.overhead O.level))
    {y y' : O.sp (baseAlg R.k)} (e : O.spBase.app y = O.spBase.app y')
    {a} (ha : O.spAct.gd.Edge a y y') :
    S.gather (f ≫ O.spBase) f c y = S.gather (f ≫ O.spBase) f c y' := by
  obtain ⟨Y,g,t,_,j,rfl⟩ := Cup.Stage.thin_image ho.bed.charted hx hd
  have hp := Cup.proper_of_factor hx.proper
    (ChartDimAPI.mono (ChartDimAPI.closed_immersion t.closed)) (show j ≫ g = _ from rfl)
  have w := (Shape.Stand.screen ho t).whir
  have eq := w.gather_push (RatFin.of_comp w.fin) hp (Shape.Stand.screen_stage hx hd).whir c
  rw [Category.assoc, ← eq, ← eq]
  exact (gather_grove ho t _ y).1 y' e (ratPt a)
    (by rw [ptMap_ratPt,ha.src]) (by rw [ptMap_ratPt,ha.tgt])

variable [S.CrossingLaw] [LensDimAPI R.k]

lemma sameWing (hi : IrreducibleSpace X.Pt) (c : ECy X (S.overhead O.level))
    (x x' : X (baseAlg R.k)) (b : Badge S (baseAlg R.k))
    (ex : b.low O.level = (f ≫ O.spBase).app x)
    (ex' : b.low O.level = (f ≫ O.spBase).app x') :
    S.wingNumber (f ≫ O.spBase) c x = S.wingNumber (f ≫ O.spBase) c x' := by
  have w := (Shape.Stand.screen_stage hx hd).whir
  have hn := RatFin.of_comp w.fin
  obtain ⟨M,hM⟩ := hx.cart
  obtain ⟨A⟩ := actionable hM
  have ne : Nonempty (Rf f (f.app x)) := ⟨x,rfl⟩
  obtain ⟨Z,I,g,F,z,hF,hz,hg,hzd,hzi,ez,lens⟩ :=
    lensCone hx.charted ho.bed.charted hx.proper hd hn A ho.bed.fresh _ ne
  choose p hl he using lens
  have st : Cup.Stage O.spAct.gd I g := ⟨hz,hg,_,hF⟩
  obtain ⟨u,hu⟩ := lensReload ho.bed hx hd hi st hzd hzi
    ⟨_,⟨ratPt z,rfl⟩,ratPt x, by rw [ptMap_ratPt,ptMap_ratPt,ez]⟩ c
  have wg := (Shape.Stand.screen_stage st hzd).whir
  have eb : b.low O.level = (g ≫ O.spBase).app z := by rw [comp_app,ez]; exact ex
  have cart := O.equivariant_spBase.actor_cart
  have := hn (f.app x)
  have reload (v) (ev : b.low O.level = (f ≫ O.spBase).app v) :
      Nat.card (Rf f (f.app x)) * S.wingNumber (f ≫ O.spBase) c v =
        S.gather (g ≫ O.spBase) g u (f.app v) := by
    apply lensSum ez hl he (RatFin.of_comp wg.fin)
    · intro t e
      obtain ⟨_,_,_,h₁,h₂,_⟩ := S.crossing_cart (hF.trans cart) hz hzd hzi z t b.data b.data eb
        (by rw [comp_app,e]; exact ev)
      exact ⟨_,h₁,h₂⟩
    · intro i
      have eq : p i ≫ f ≫ O.spBase = g ≫ O.spBase := by rw [← Category.assoc,(hl i).over]
      rw [← hu _ (hl i).proper (hl i).over,
        (S.whirLaw _).push w (hl i).proper (eq.symm ▸ wg),eq]
  have pos : 0 < Nat.card (Rf f (f.app x)) := Nat.card_pos
  apply mul_left_cancel₀ (show (Nat.card (Rf f (f.app x)) : ℚ) ≠ 0 from by positivity)
  rw [reload x ex, reload x' ex']
  obtain ⟨_,_,a,h₁,h₂,_⟩ := S.crossing_cart (hM.trans cart) hx.charted hd hi x x' b.data b.data ex ex'
  exact sameScreen ho st hzd u (ex.symm.trans ex') ((show H.Edge a x x' from ⟨h₁,h₂⟩).push M)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
