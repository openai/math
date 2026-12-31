module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetStitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.LiftNear

/-! # Through-stitch near bound -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {Q : Osc F}
variable {m : ℕ∞}

lemma cast_stitch (h : 0 < m) (x : S.atlas ⊤ Q.pool) (y : S.atlas m Q.pool) :
    S.castJet Q _ (stitch h x y) = Matrices.stitch h (S.castJet Q _ x) (S.castJet Q _ y) :=
  Matrices.map_stitch h x y _

variable {δ : ℝ}

private lemma top_stitch (h : 0 < m)
    (x : S.Matrices (Q.MerJet ⊤)) (y : S.Matrices (Q.MerJet m))
    (hy : Matrices.JetAgrees Q y (Matrices.map (JetRing.lower le_top) x) δ) :
    Matrices.JetAgrees Q (Matrices.stitch h x y) x δ := by
  have k (a : Q.MerJet ⊤) (b : Q.MerJet m) (he : Q.JetDeep (b - JetRing.lower le_top a) δ) :
      Q.JetDeep (JetRing.stitch a b - a) δ := by
    intro i hi
    rw [JetRing.stitch,add_sub_cancel_right,JetRing.coeff_of,JetRing.out_coeff]
    split
    · exact he ..
    · rw [norm_zero]; positivity
  exact ⟨fun i j e a b => k _ _ (hy.before i j e a b),fun i e a b => k _ _ (hy.last i e a b)⟩

lemma rows (x : S.atlas ⊤ Q.poolBall) :
    S.castJet Q ⊤ ((S.atlas ⊤).map Q.intoPool x) =
      (Matrices.map WB.of (S.full x)).merJet ⊤ := by
  simpa only [forget_refl,castJet_pod] using congrArg (S.castJet Q ⊤) (intoPool_full x ⊤)

lemma agree_merJet {x y : S.Matrices Q.WB} (h : x.merJet ⊤ = y.merJet ⊤) : x = y := by
  have inj : Function.Injective (Q.toMerJet ⊤) :=
    JetRing.topEquiv.injective.comp WB.witt_injective
  exact funext fun i => Profile.VertexData.ext
    (fun j => Gauge.map_injective inj (congrArg (fun m => (m i).before j) h))
    (Gauge.map_injective inj (congrArg (fun m => (m i).last) h))

lemma stitch_near {l : ℕ} (h : 0 < (l : ℕ∞))
    (x : S.atlas ⊤ Q.poolBall) (y : S.atlas l Q.poolBall) (hd : 0 < δ)
    (k : ∀ i : S.camera l,
      Q.pnBall (S.pixel i y - S.pixel i ((S.forget le_top).app x)) ≤ Real.exp (-δ)) :
    Matrices.Near Q (.const (δ / R.p^l)) (S.full x) (S.full (stitch h x y)) := by
  have ha := Matrices.wbPole (Q := Q) (S.full x)
  have j := jetAgrees_of_pixel (u := (S.atlas l).map Q.intoPool y)
    le_rfl hd.le ha fun i => by
      rw [← intoPool_full,pixel_map,pixel_map,← map_sub,Q.pn_intoPool]
      exact k i
  rw [sub_zero] at j
  have jy : Matrices.JetAgrees Q
      ((Matrices.map WB.of (S.full (stitch h x y))).merJet ⊤)
      ((Matrices.map WB.of (S.full x)).merJet ⊤) (δ / R.p^l) := by
    rw [←rows,←rows,map_stitch,cast_stitch]
    apply top_stitch
    rw [←castJet_forget,(S.forget _).naturality,intoPool_full,castJet_pod]
    exact j
  have : 0 < R.p := Nat.Prime.pos Fact.out
  obtain ⟨z,g,e⟩ := jy.lift le_rfl (by positivity) ha
  rw [agree_merJet e,mul_zero,sub_zero] at g
  exact Matrices.near_iff_agrees.mpr g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
