module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button

/-!
# Slice readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark

open ArithmeticGeometry.Langlands
open Ordnance

lemma depth_rat {F} {C : Scene S F} {t} (act : A.Active C t) :
    ∃ q : ℚ, A.depth = q * Real.log R.p := by
  have nz : (t : F.K) ≠ 0 := fun e => act.nonzero (Subtype.ext e)
  obtain ⟨q,e⟩ := F.value nz
  change ‖t‖ = _ at e
  exact ⟨q, by rw [← act.depth,e,log_pRad,neg_mul,neg_neg]⟩

lemma valid_wide {F} {C : Scene S F} {t} (act : A.Active C t) (y : S.Coast) :
    (A.reservoirBasin y).Valid ∧ (A.reservoirBasin y).Mild (A.depth / 4) := by
  obtain ⟨q,e⟩ := depth_rat act
  refine ⟨⟨.const one_pos,fun _ _ => ⟨1,(Rat.cast_one ..).symm⟩,
    div_pos A.positive (by norm_num), ⟨q/4,?_⟩, A.D.plaques.alg.univ_mem,fun _ _ => rfl⟩,
    fun _ _ => (mul_one _).le⟩
  change A.depth / 4 = _
  rw [e,Rat.cast_div,Rat.cast_ofNat,div_mul_eq_mul_div]

namespace Die
variable {z : Die A} {X : A.Rig} {d}
    (h : X.Pumped z.p.axle d) {i} {V : ValEnv R.k} {x : X.M.space V.R}
    (p : V.center (X.M.map.app x) = Axle.spot (X.O.spIncl.app (X.r.lands z.p.b i)))
include h p

lemma dry (hi : i ∉ A.D.plaques.extend z.basin.U) (ht) :
    VDivR.eval V x ht d = 0 := by
  apply h.dry _ _ ht i ((ptMap_point ..).trans p)
  rintro ⟨j,hj,m⟩
  have st : j ∈ z.p.b.coast.stab := z.p.b.coast_stab.symm ▸ hj
  exact hi (saturated z.valid st m)

lemma wet (hi : i ∈ A.D.plaques.extend z.basin.U) (ht)
    {v : R.meadow S.Rung V.R} (hz : V.center v = Axle.spot (Axle.zero S))
    (he : X.O.base.app (X.M.map.app x) = (S.forget le_top).app (z.p.b.plumb.app v))
    (r : ℝ) :
    r ≤ VDivR.eval V x ht d ↔
      r ≤ z.basin.cap / A.depth * V.val (V.ι (X.farm.param.val x)) ∧
      ∀ j, core.proj R.p _ (v j) ≠ 0 →
        r * z.basin.w.rung j ≤ V.val (V.ι (core.proj R.p _ (v j))) := by
  have e : z.basin.cap / A.depth = z.p.f.cap := mul_div_cancel_right₀ _ A.positive.ne'
  erw [h.wet V x ht i v ((ptMap_point ..).trans p) hi hz he,e]
  refine z.p.f.le_iff.trans (and_congr Iff.rfl ?_)
  rw [(Shape.bijective_toRung (S := S)).2.forall]
  simp only [Shape.Depths.rung_toRung]
  rfl

end Die
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
