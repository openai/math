module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Acre
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import OAI.NumberTheory.Langlands.AG.GD.FreshHull

/-!
# Width at the base product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Topology Filter

namespace Ordnance

private lemma relAmple [VistaAPI S] {A : Ordnance S} {f : Fan S}
    (X : A.PeakBody f) (e : IsIso X.P.base) :
    RelAmple X.farm.special.map (X.P.hyper.pull X.farm.gdSp).val := by
  have t : IsPullback X.P.base X.P.sil.map prod.fst (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have sq := t.paste_horiz (prod.isPullback _ _).flip
  exact ((VistaAPI.vista f).ample.base sq).base X.P.sil.cart

theorem floorAPI [VistaAPI S] [ChartedAPI R.k] [LandAPI S] [GD.TileAPI R.k] :
    FloorAPI S := by
  constructor
  intro A f X h e
  have hc := X.sound.layer.habit.chart_sp
  have hb : X.O.land.gd.TileBase :=
    (LandAPI.fresh X.O.land.act).toAiry.tileBase hc
  let v : Special.Map (.refl X.O) X.farm.special X.O.land :=
    ⟨_, rfl, X.farm.special.equivariant⟩
  have hx : Charted X.farm.special.space :=
    X.sound.charted.pullback hc X.sound.layer.charted X.P.sil.cart
  let L := X.P.hyper.pull X.farm.gdSp
  have ha := GD.TileAmple.of_relAmple (relAmple X e) hc hx X.O.land.gd
  refine ⟨h.tiled.transfer hb v.gdMap (v.cart_of_level rfl) hx L ha, ?_⟩
  intro w hw
  have hperturb := h.tiled.perturb hb v.gdMap (v.cart_of_level rfl) hx L ha (h.price hw)

  have ht : Tendsto (fun ε => (ε * f.unitSlope)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using
      tendsto_inv_nhdsGT_zero.atTop_mul_const' (inv_pos.mpr f.unitSlope_pos)
  filter_upwards [ht.eventually hperturb, self_mem_nhdsWithin] with ε hpos he
  have p := mul_pos (show 0 < ε from he) f.unitSlope_pos
  rw [v.pull_hrz (by exact_mod_cast h.pos)] at hpos
  have t := X.G.positive.smul_mem p hpos
  rw [smul_add, smul_smul, mul_inv_cancel₀ p.ne', one_smul] at t
  unfold PeakBody.rate Needle.xi
  rw [smul_smul, EPicR.pull_cls, add_comm]
  exact t

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
