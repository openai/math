module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WatermarkTap
public import OAI.NumberTheory.Langlands.AG.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau

/-!
# Rig testing at one active scene

Reflection to canopy costs uses anchored tests of all fees together.
Require level high enough that every layer point through that canopy
is visible from a frame at the given scene. No density assertion on the
whole model is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


set_option backward.isDefEq.respectTransparency.types false in
lemma FieldOver.eval_unscaled {G : Ground} (F : FieldOver G)
    {X : Space G.k} {H : GD X} {t : Parameter H} (x : X F.ring) (hx)
    {a : ℝ} (ha : 0 < a) :
    a • VDivR.eval (t := t) (F.valEnv ha) x hx =
      VDivR.eval F.naturalEnv x hx := by
  apply RealCoeff.ext
  intro d
  rw [LinearMap.smul_apply, VDivR.eval_of, VDivR.eval_of, smul_eq_mul]
  induction d with | div L =>
  have e (z : F.K) : a * (F.valEnv ha).val z = F.naturalEnv.val z := by
    change a * (_ / a) = -Real.log ‖(z : F.K)‖ / 1
    rw [mul_div_cancel₀ _ ha.ne',div_one]
  exact e _

namespace Ordnance
variable {X : A.Rig} {F : FieldOver R.toGround} {C : Scene S F} {t : unitBall F.K}

lemma Active.read_unscaled [PlateauAPI R] (act : A.Active C t)
    (y : C.Framed) {i} {x} (arr : X.M.Arrived X.r t y.pilot i x) (hx) :
    X.M.read X.r t y.strings i = VDivR.eval F.naturalEnv x hx :=
  ((act.calibrated X).read_spec y arr).trans (F.eval_unscaled x hx (act.calibrated X).pos)

lemma Active.water_test [AnchorAPI R.k] (act : A.Active C t)
    {s : Set X.farm.space.Pt} (hs : IsLocallyClosed s)
    {U : Set (VDivR X.farm.param → ℝ)} (hu : IsClosed U)
    (he : ∀ x hx, X.farm.param.val x = (t : F.ring) →
       F.naturalEnv.center x ∈ s → ⇑(VDivR.eval F.naturalEnv x hx) ∈ U)
    (v : X.farm.param.Touch) (hv : v.center ∈ s) :
    (fun d => A.depth * v.eval d) ∈ U := by
  let K := F.naturalEnv
  have : IsAlgClosed K.K := IsAlgClosed.of_ringEquiv (k := F.K) _ (.refl _)
  have e : K.val (K.ι t) = A.depth := (div_one _).trans act.depth
  let f : (VDivR X.farm.param → ℝ) → (VDivR X.farm.param → ℝ) :=
    fun g d => A.depth * g d
  have cf : Continuous f := continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  have h := VHeight.anchor X.nice.charted K t act.nonzero (e.symm ▸ A.positive)
    hs (VHeight.ofDivR X.farm.param) VHeight.visible_ofDivR (hu.preimage cf)
    (fun x hx g p => by
      rw [Set.mem_preimage, e]
      convert he x hx g p using 1
      funext d
      exact mul_div_cancel₀ _ A.positive.ne')
    v.A v.x v.hx (lt_of_lt_of_eq zero_lt_one v.norm.symm) hv
  have n : VHeight.scalar X.farm.param v.A ⟨v.x, v.hx⟩ = 1 := v.norm
  erw [n] at h
  simp only [div_one] at h
  exact h

namespace Rig

lemma isClosed_arbor (X : A.Rig) (b) : IsClosed (X.arbor b) :=
  ((GD.isClosed_hull _ _).preimage (continuous_ptMap _)).preimage (continuous_ptMap _)

def Situ (X : A.Rig) (b : Badge S R.home) : Prop :=
  ∀ {F} {C : Scene S F} {t}, A.Active C t →
    ∀ x : X.M.space F.ring, X.farm.param.val x = (t : F.ring) →
      F.naturalEnv.center x ∈ X.arbor b →
      ∃ (y : C.Framed), ∃ i, X.M.Arrived X.r t y.pilot i x

lemma eventually_situ [AxleLaw S] (b : Badge S R.home) :
    ∀ᶠ l : ℕ in atTop, ∀ {A : Ordnance S} (X : A.Rig), X.O.level = l → X.Situ b := by
  obtain ⟨l,h⟩ := AxleLaw.board b
  filter_upwards [eventually_ge_atTop l]
  rintro _ hi A X rfl F C t act x hx hv
  apply h X.screen X.nice.layer hi C act.nonzero act.small (X.M.map.app x) hx
  erw [ValEnv.center, ← ptMap_point]
  exact hv

lemma Situ.raindrops [AnchorAPI R.k] [PlateauAPI R]
    {b} (h : X.Situ b) : X.Raindrops b := by
  intro F C t act v hv
  refine act.water_test (X.isClosed_arbor b).isLocallyClosed isClosed_closure ?_ v hv
  intro x hx g p
  obtain ⟨y,i,arr⟩ := h act x g p
  exact subset_closure ⟨y.strings,i,by rw [act.read_unscaled y arr hx]; rfl⟩
end Rig
end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
