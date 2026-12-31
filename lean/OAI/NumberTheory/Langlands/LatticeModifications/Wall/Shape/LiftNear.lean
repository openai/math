module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PixelBound
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable
public import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough
public import OAI.NumberTheory.Langlands.LatticeModifications.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear

/-!
# Lifting nearby integral atlas points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {Q : Osc F} {m : ℕ∞} {ℓ : ℕ} {r δ : ℝ}

namespace Matrices

lemma wbPole (x : S.Matrices Q.W) : (map WB.of x).Pole 0 :=
  ⟨fun i j => (Gauge.wb_pole_zero_iff _).mpr ⟨(x i).before j,rfl⟩,
    fun i => (Gauge.wb_pole_zero_iff _).mpr ⟨(x i).last,rfl⟩⟩

lemma wbPole_iff (x : S.Matrices Q.WB) :
    x.Pole 0 ↔ ∃ y, map WB.of y = x := by
  constructor
  · intro h
    choose a ha using fun i j => (Gauge.wb_pole_zero_iff _).mp (h.before i j)
    choose b hb using fun i => (Gauge.wb_pole_zero_iff _).mp (h.last i)
    exact ⟨fun i => (a i,b i), funext fun i => Profile.VertexData.ext (ha i) (hb i)⟩
  · rintro ⟨y,rfl⟩; exact wbPole y

lemma Agrees.pole {x y : S.Matrices Q.WB} (h : x.Agrees y δ) (hx : x.Pole r)
    (le : -δ ≤ r) : y.Pole r :=
  ⟨fun i j => (h.before i j).pole (hx.before i j) le,
    fun i => (h.last i).pole (hx.last i) le⟩

lemma near_iff_agrees {x y : S.Matrices Q.W} :
    Near Q (.const δ) x y ↔ (map WB.of x).Agrees (map WB.of y) δ := by
  constructor
  · exact fun h => ⟨fun i j => (Gauge.congr_integral_iff ..).mp ((h i).before j),
      fun i => (Gauge.congr_integral_iff ..).mp (h i).last⟩
  · exact fun h i => ⟨fun j => (Gauge.congr_integral_iff ..).mpr (h.before i j),
      (Gauge.congr_integral_iff ..).mpr (h.last i)⟩

end Matrices

lemma snapshot_full {A : R.Alg} (x : S.atlas ⊤ A) (m : ℕ∞) :
    S.snapshot ((S.forget (m := m) le_top).app x) =
      Matrices.map JetRing.of (S.full x) :=
  congrArg (fun f => Matrices.map f x)
    (show (JetRing.map _).comp (JetRing.lower le_top) = JetRing.of.comp (R.unjet A) from by
      apply RingHom.ext
      intro z
      obtain ⟨a,rfl⟩ := JetRing.of_surjective z
      rw [RingHom.comp_apply,RingHom.comp_apply,Ground.unjet_of,JetRing.lower_of,JetRing.map_of])

lemma intoPool_full (x : S.atlas ⊤ Q.poolBall) (m : ℕ∞) :
    (S.atlas m).map Q.intoPool ((S.forget le_top).app x) =
      S.pod m (Matrices.map WB.of (S.full x)) := by
  apply (S.castJet Q m).injective
  rw [castJet_pod]
  change S.snapshot _ = _
  rw [snapshot_map,snapshot_full]
  exact congrArg (fun f => Matrices.map f (S.full x))
    (show (JetRing.map _).comp JetRing.of = (Q.toMerJet m).comp WB.of from
      RingHom.ext fun z => by
        rw [RingHom.comp_apply,RingHom.comp_apply,Osc.toMerJet,
          RingHom.comp_apply,WB.witt_of,JetRing.map_of]
        rfl)


lemma lift_near (Q : Osc F)
    {x : S.atlas ⊤ Q.poolBall} {y : S.atlas ℓ Q.poolBall} (hδ : 0 < δ)
    (h : ∀ i : S.camera ℓ,
      Q.pnBall (S.pixel i y - S.pixel i ((S.forget le_top).app x)) ≤ Real.exp (-δ)) :
    ∃ x' : S.atlas ⊤ Q.poolBall,
      (S.forget le_top).app x' = y ∧
      Matrices.Near Q (.const (δ / R.p^ℓ)) (S.full x) (S.full x') := by
  have ha := Matrices.wbPole (Q := Q) (S.full x)
  have hd : 0 < δ / R.p^ℓ := by
    have : 0 < R.p := Nat.Prime.pos Fact.out
    positivity
  have hj := jetAgrees_of_pixel (u := (S.atlas ℓ).map Q.intoPool y)
    le_rfl hδ.le ha fun i => by
      rw [← intoPool_full,pixel_map,pixel_map,← map_sub,Q.pn_intoPool]
      exact h i
  rw [sub_zero] at hj
  obtain ⟨b,hb,by'⟩ := hj.lift le_rfl hd ha
  rw [mul_zero,sub_zero] at hb
  obtain ⟨b,rfl⟩ := (Matrices.wbPole_iff _).mp (hb.pole ha (neg_nonpos.mpr hd.le))
  obtain ⟨x',rfl⟩ := (S.full_bijective (A := Q.poolBall)).surjective b
  refine ⟨x', ?_, Matrices.near_iff_agrees.mpr hb⟩
  apply S.ext_pixel
  intro i
  apply Q.intoPool_injective
  rw [← pixel_map, ← pixel_map, intoPool_full,S.pod_eq_iff.mpr by']


lemma pixel_of_near (Q : Osc F) {x y : S.atlas ⊤ Q.poolBall}
    (hδ : 0 ≤ δ) (h : Matrices.Near Q (.const δ) (S.full x) (S.full y))
    (i : S.camera ℓ) :
    Q.pnBall (S.pixel i ((S.forget le_top).app x) - S.pixel i ((S.forget le_top).app y)) ≤
      Real.exp (-δ) := by
  rw [← Q.pn_intoPool, map_sub, ← pixel_map, ← pixel_map,intoPool_full,intoPool_full]
  simpa only [zero_mul,sub_zero] using pixel_close le_rfl hδ (Matrices.wbPole (Q := Q) (S.full x))
    (Matrices.near_iff_agrees.mp h) i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
