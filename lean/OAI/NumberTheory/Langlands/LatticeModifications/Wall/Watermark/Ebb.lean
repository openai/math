module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Spring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rain

/-!
# A measured unary bump in the deep range

Apply the axle's moving variant at speed one. The price test is the
same as for shallow basins; the sample is carried out at an *actual*
moving labelling slice to arbitrarily high but finite jet accuracy.
Use spring approximation via the drift law. No joint positivity is
needed for this construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Watermark
open Shape Scene Axle _root_.CategoryTheory

variable {F : FieldOver R.toGround} {C : Scene S F}
variable {D : Setting R}

private lemma shifted (surj : Function.Surjective (Framed.pilot (C := C))) (y : C.Framed)
    {z : R.meadow S.Rung F.ring} (hz : (R.meadow S.Rung).map F.red z = zero S) :
    ∃ x : C.Framed, x.pilot.badge = y.pilot.badge ∧
      x.data = y.data * rise (fun j => core.proj R.p _ (z j)) := by
  let zs : S.Rung → F.ring := fun j => core.proj R.p _ (z j)
  obtain ⟨a,ha⟩ := (S.full_bijective (A := F.ring)).2 (y.data * rise zs)
  have hzr : F.red.hom.toRingHom ∘ zs = 0 := funext fun j =>
    ((ConcreteCategory.congr_hom (core.map_proj R.p F.red) (z j)).symm.trans <|
      congrArg (core.proj R.p _) (congrFun hz j)).trans (map_zero (core.proj R.p _).hom)
  have red : (S.atlas _).map F.red a = y.pilot.badge.data := by
    apply S.full_bijective.1
    rw [← Pilot.red,S.full_map,S.full_map,Framed.pilot_full,ha,map_mul,
      map_rise,hzr,rise_zero,mul_one]
  obtain ⟨x,hx⟩ := surj ⟨a,y.pilot.badge,red⟩
  exact ⟨x,by rw [hx],by rw [← Framed.pilot_full,hx]; exact ha⟩

private lemma banking [PlumbAxleLaw S] [DriftLaw S] (hp : Pixel S)
    (surj : Function.Surjective (Framed.pilot (C := C))) (s : F.Spring)
    {w : Well D C} (v : w.Valid) (hw : w.w = .const 1) (L : ℕ) :
    ∀ᶠ i in atTop, ∃ a : Axle D S, a.Good ∧
      ∃ b : a.Float, b.Ready ∧ b.Banks w.cap L w.y (s.t i) (deep w).price := by
  obtain ⟨y,hy⟩ := Scene.strings_surjective w.y
  filter_upwards [DriftLaw.eventually s.t s.small (fun x _ => s.eventually x)
    w.cap L y.pilot] with i drift
  obtain ⟨q,hq⟩ := v.cap_rat
  let c : ℚ := q * (s.den i : ℕ)
  have hc : w.cap = c * -Real.log ‖s.t i‖ := by
    rw [hq,s.depth,Rat.cast_mul,Rat.cast_natCast,mul_assoc,mul_div_cancel₀]
    positivity
  have ht := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (s.nonzero i)) (s.small i))
  have cp : 0 < (c : ℝ) :=
    pos_of_mul_pos_left (hc ▸ v.cap_pos) ht.le
  let f : Face S := ⟨w.w,v.native,v.rat,c,cp,c,rfl⟩
  let a : Axle D S := f.axle y.pilot.badge w.U 1
  obtain ⟨b,hb,g⟩ := drift a rfl
  have flat (i j) : w.cap * w.w i j = w.cap := by rw [hw]; exact mul_one _
  have hr : (deep w).Rides a w.cap :=
    ⟨deep_ready v,(congrArg berth hy.symm).trans (berth_strings _),rfl,v.cap_pos,
     fun i j => (flat i j).le,
     fun i j => (one_mul w.cap).le.trans (flat i j).ge⟩
  refine ⟨a,f.good _ v.large one_pos,b,hb,s.nonzero _,s.small _,(deep w).price_smul,
    hr.support, ?_, ?_⟩
  · intro x z d e px pz n
    have h := hr.test px pz n
    simp only [show a.r = 1 from rfl,one_mul,crossNear_iff] at h
    exact h
  · intro d u z hu hd hz he
    obtain ⟨x,badge,xe⟩ := shifted surj y hz
    refine ⟨x,badge,?_,hr.toReady.sample hp f rfl hy.symm hd badge _ hz xe
      _ _ _ he hc⟩
    rw [xe,← y.pilot_full]
    exact g _ _ he

theorem ebb [PlumbAxleLaw S] [DriftLaw S] [FloatLaw S] [ScreenAPI R]
    [BuildAPI R] [PlateauAPI R] (hp : Pixel S)
    (surj : Function.Surjective (Framed.pilot (C := C))) (s : F.Spring)
    {w : Well D C} (v : w.Valid) (hw : w.w = .const 1) :
    ∃ M : ℝ, ∀ᶠ i in atTop, ∀ A : Ordnance S,
      let B := {A with D := D}
      B.Active C (s.t i) →
      (∀ j (n : ℕ+), B.N j = some n → M < (n : ℕ) * B.depth) →
      ∃ (X : B.Rig) (d : VDivR X.farm.param), RealCoeff.Rational d ∧
        ∀ x k, X.M.read X.r (s.t i) x k d = w.stoneHeight x k := by
  obtain ⟨L,M,h⟩ := FloatLaw.turn w.y v.cap_pos
  refine ⟨M,?_⟩
  filter_upwards [banking hp surj s v hw L]
  rintro i ⟨a,good,b,rdy,banks⟩ A B act foc
  obtain ⟨_,e⟩ := act.compatible
  obtain ⟨U,hu,ex⟩ := ScreenAPI.exhibit a.b good.large
  obtain ⟨l,run⟩ := h good rdy banks e (by rw [act.depth]; exact foc) hu ex
  obtain ⟨Z,hz,uz,lev⟩ := ScreenAPI.raise hu (le_max_left _ (max l B.floor))
  obtain ⟨f,m⟩ := run Z uz hz (by omega)
  obtain ⟨Y,nice,loose,d,hc,yields⟩ := BuildAPI.build hz m.verdant
    act.nonzero act.small m.nudge
  let X : B.Rig := ⟨Z.toLayer,Z.reading,Y,nice,loose,show B.floor ≤ Z.level by omega⟩
  refine ⟨X,d,yields.rational,?_⟩
  intro x k
  obtain ⟨y,rfl⟩ := Scene.strings_surjective x
  obtain ⟨p,hp⟩ := ((act.calibrated X).unique y.pilot k).exists
  have hn : X.farm.param.val p ≠ 0 := hp.param.symm ▸ act.nonzero
  rw [act.read_unscaled y hp hn,← deep_price]
  exact (congrFun (congrFun hc F.naturalEnv) ⟨p,hn⟩).trans (m.pays y k _ _ hp)

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
