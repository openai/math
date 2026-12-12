module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursions
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.MomentFlags
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.MomentContinuation

/-!
# Transport of polylogarithmic flags along a disk

Continue the uncentered moments using the sheet logarithms in a half-level
ball. The resulting flags are horizontal. At an endpoint in the convergence
region, the difference between the transported flag and the standard flag is
an integral jump.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open OAI.Analysis.Harmonic
open Metric Filter Topology Matrix OAI.NumberTheory.Transcendence.Schanuel

variable (s : Shape) {N : ℕ}

/-- Sheet logs, supplied also at inactive letters.
Only evaluations on the support are relevant. -/
abbrev SheetLogFamily (N : ℕ) := (s.Q →₀ ℕ) → ZMod N → ℂ

def standardSheetLogs (N : ℕ) (x : s.Q → ℂ) : s.SheetLogFamily N :=
  fun a => principalSheetLog (dot a x)

variable [NeZero N]

def continuedMoments (x : s.Q → ℂ) (W : s.SheetLogFamily N) : s.MomentSequence :=
  fun a => continueMoment (dot a x) (W a)

variable (c : s.Code)

/-- Log-sheet disk conditions (all letters of the code).
By design the spin identity holds on a neighborhood. -/
structure AnalyticSheetTransport (ℓ : ℂ → s.Q → ℂ) (W : ℂ → s.SheetLogFamily N) : Prop where
  logAna : AnalyticOnNhd ℂ ℓ (closedBall 0 1)
  sheetAna : ∀ a ∈ s.support c, ∀ b, AnalyticOnNhd ℂ (fun t => W t a b) (closedBall 0 1)
  spinEq : ∀ a ∈ s.support c, ∀ b, ∀ z ∈ closedBall 0 1,
    ∀ᶠ t in 𝓝 z, spin (W t a b) = sheetFactor (dot a (ℓ t)) b
  slack : ∀ a ∈ s.support c, ∀ z ∈ closedBall 0 1, ‖dot a (ℓ z)‖ < N/2

namespace AnalyticSheetTransport

local notation "D" => closedBall (0 : ℂ) 1
variable {s c} {ℓ : ℂ → s.Q → ℂ} {W : ℂ → s.SheetLogFamily N}

omit [NeZero N] in
lemma spin_eq (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c)
    (b) {z} (hz : z ∈ D) :
    spin (W z a b) = sheetFactor (dot a (ℓ z)) b :=
  (h.spinEq a ha b z hz).self_of_nhds

lemma continuedMoments_ana (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c) (k) :
    AnalyticOnNhd ℂ (fun t => s.continuedMoments (ℓ t) (W t) a k) D :=
  fun z hz => continueMoment_ana (dot_ana _ (h.logAna z hz)) (fun b => h.sheetAna a ha b z hz)
    (h.slack a ha z hz) k

lemma continuedMoments_deriv (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c)
    {z} (hz : z ∈ D) (k) :
    HasDerivAt (fun t => s.continuedMoments (ℓ t) (W t) a k)
      (-(deriv (fun t => ∑ b, W t a b) z) * (-dot a (ℓ z))^k) z :=
  continueMoment_deriv (dot_ana _ (h.logAna z hz)) (fun b => h.sheetAna a ha b z hz)
    (h.slack a ha z hz) (fun b => h.spinEq a ha b z hz) k

lemma horizontal (h : s.AnalyticSheetTransport c ℓ W) :
    Interpolation.Horizontal (fun j => (s.grade j : ℤ))
      (fun t => (s.flagOfMoments c (ℓ t) (s.continuedMoments (ℓ t) (W t))).val) where
  hol z hz := s.flagOfMoments_analytic c (x := ℓ) (f := fun t => s.continuedMoments (ℓ t) (W t))
    (h.logAna z hz)
    (fun _ ha k _ => h.continuedMoments_ana ha k z hz)
  step z hz := s.steps_flagOfMoments c (x := ℓ) (f := fun t => s.continuedMoments (ℓ t) (W t))
    (h.logAna z hz).differentiableAt.hasDerivAt
    (fun a => -(deriv (fun t => ∑ b, W t a b) z)) (fun _ ha k _ => h.continuedMoments_deriv ha hz k)

omit [NeZero N] in
lemma comp (h : s.AnalyticSheetTransport c ℓ W) {g} (hg : AnalyticOnNhd ℂ g D) (hm : Set.MapsTo g D D) :
    s.AnalyticSheetTransport c (ℓ ∘ g) (W ∘ g) where
  logAna := h.logAna.comp hg hm
  sheetAna a ha b := (h.sheetAna a ha b).comp hg hm
  spinEq a ha b z hz := (hg z hz).continuousAt.eventually (h.spinEq a ha b _ (hm hz))
  slack a ha _ hz := h.slack a ha _ (hm hz)

omit [NeZero N] in
lemma sheet_stationary (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c)
    (hst : ∀ t ∈ D, dot a (ℓ t) = dot a (ℓ 0)) (b) {z} (hz : z ∈ D) :
    W z a b = W 0 a b := by
  have h0 : (0:ℂ) ∈ D := by simp
  let f t := W t a b - W 0 a b
  have hc : ContinuousOn f D :=
    (h.sheetAna a ha b).continuousOn.sub continuousOn_const
  have hm : Set.MapsTo f D (Set.range (Int.cast : ℤ → ℂ)) := by
    intro t ht
    have e : spin (f t) = 1 :=
      (spin_sub ..).trans ((div_eq_one_iff_eq (spin_ne _)).mpr
        (by rw [h.spin_eq ha b ht, h.spin_eq ha b h0, hst t ht]))
    obtain ⟨n,hn⟩ := spin_eq_one.mp e
    exact ⟨n, hn.symm⟩
  exact sub_left_inj.mp ((convex_closedBall ..).isPreconnected.constant_of_mapsTo
    Complex.isometry_intCast.isEmbedding.isInducing.isDiscrete_range hc hm hz h0)

end AnalyticSheetTransport

lemma flagOfMoments_continuedMoments_standardSheetLogs {x} (W : s.SheetLogFamily N)
    (hw : ∀ a ∈ s.support c, ∀ b, W a b = principalSheetLog (dot a x) b)
    (hs : ∀ a ∈ s.support c, ‖dot a x‖ < N/2)
    (hu : ∀ a ∈ s.support c, ‖spin (dot a x)‖ < 1) :
    s.flagOfMoments c x (s.continuedMoments x W) = s.flag c x := by
  rw [flag_flagOfMoments]
  refine s.flagOfMoments_congr c (fun a ha k _ => ?_)
  rw [continuedMoments, standardMoments, funext (hw a ha), continueMoment_principalSheetLog N (hu a ha) (hs a ha)]

variable (i : s.Q)

/-- Lift of `headwind` using centered representatives. -/
def airstream (δ : s.Sheet c i (ZMod N) → ℤ) : s.Lifts ℤ :=
  ∑ p, δ p • s.res c p.1 p.2.valMinAbs

lemma map_airstream (A : Type*) [CommRing A] (δ : s.Sheet c i (ZMod N) → ℤ) :
    s.mapLifts (Int.castRingHom A) (s.airstream c i δ) =
      ∑ p, (δ p : A) • s.res c p.1 (p.2.valMinAbs : A) := by
  rw [airstream, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [mapLifts_smul, map_res]; rfl

lemma mix_continuedMoments_sub (x) (V W : s.SheetLogFamily N)
    (δ : s.Sheet c i (ZMod N) → ℤ)
    (h : ∀ p : s.Sheet c i (ZMod N), W p.1 p.2 = V p.1 p.2 + (δ p : ℂ))
    (hst : ∀ a ∈ s.support c, a i = 0 → W a = V a) :
    s.mix c (s.continuedMoments x V) - s.mix c (s.continuedMoments x W) =
      s.mapLifts (Int.castRingHom ℂ) (s.airstream c i δ) := by
  rw [mix_sum, mix_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (show s.active c i ⊆ s.support c from Finset.filter_subset ..)
    (fun a ha hn => by
      have : a i = 0 := by_contra fun hne => hn (s.mem_active.mpr ⟨ha,hne⟩)
      rw [continuedMoments, continuedMoments, hst a ha this, sub_self])]
  rw [← Finset.sum_attach, Finset.attach_eq_univ, map_airstream, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [res_momentLift, ← map_smul, ← map_sum, ← map_sub]
  refine congrArg (s.momentLift c a) ?_
  funext k
  rw [Pi.sub_apply, continuedMoments, continuedMoments, show W a = V a + fun b => (δ (a,b) : ℂ) from
    funext fun b => h (a,b), continueMoment_add]
  simp [mul_comm]

namespace Label

variable {s c i}

/-- Lift of the jump to an integer matrix. -/
def integralTransport (L : s.Label c i N) (z : Circle) : GL s.Wire ℤ :=
  s.shear (s.airstream c i (L.wind z)) * s.trans (Pi.single i (L.d z))

lemma integralTransport_map (L : s.Label c i N) (z : Circle) (A : Type*) [CommRing A] :
    GeneralLinearGroup.map (Int.castRingHom A) (L.integralTransport z) =
      s.shear (s.mapLifts (Int.castRingHom A) (s.airstream c i (L.wind z))) *
        s.trans (Pi.single i (L.d z : A)) := by
  rw [integralTransport, map_mul, map_shear, map_trans]
  rw [show Int.castRingHom A ∘ Pi.single i (L.d z) =
    Pi.single i (L.d z : A) by funext; simp [Pi.single_apply]]

lemma integralTransport_jump (L : s.Label c i N) (z : Circle) :
    GeneralLinearGroup.map (Int.castRingHom _) (L.integralTransport z) = L.jump z := by
  simp [integralTransport_map, map_airstream, ZMod.coe_valMinAbs, jump, G, headwind]

lemma integralTransport_step (L : s.Label c i N) (z : Circle)
    {x y} (W : s.SheetLogFamily N)
    (hxy : y = x + Pi.single i (L.d z : ℂ))
    (hw : ∀ p : s.Sheet c i (ZMod N),
      W p.1 p.2 = principalSheetLog (dot p.1 y) p.2 + (L.wind z p : ℂ))
    (hst : ∀ a ∈ s.support c, a i = 0 → W a = principalSheetLog (dot a y))
    (hs : ∀ a ∈ s.support c, ‖dot a y‖ < N/2)
    (hu : ∀ a ∈ s.support c, ‖spin (dot a x)‖ < 1) :
    s.flagOfMoments c y (s.continuedMoments y W) =
      GeneralLinearGroup.map (Int.castRingHom ℂ) (L.integralTransport z) * s.flag c x := by
  have hu' (a) (ha : a ∈ s.support c) : ‖spin (dot a y)‖ < 1 := by
    rw [hxy, dot_add, dot_single, spin_add, spin_nat, spin_intCast, one_pow, mul_one]
    exact hu a ha
  have hfaq : s.flag c y = s.trans (Pi.single i (L.d z : ℂ)) * s.flag c x := by
    let d : s.Q → ℤ := Pi.single i (L.d z)
    rw [hxy, show Pi.single i (L.d z : ℂ) = (fun j => (d j : ℂ)) by
      funext j; simp [d, Pi.single_apply]]
    exact s.flag_add_int c x d
  rw [integralTransport_map, ← s.mix_continuedMoments_sub c i y (s.standardSheetLogs N y) W _ hw hst,
    mul_assoc, ← hfaq,
    ← s.flagOfMoments_continuedMoments_standardSheetLogs c (s.standardSheetLogs N y) (fun _ _ _ => rfl) hs hu',
    flagOfMoments, flagOfMoments, ← mul_assoc, ← shear_add]
  simp [sub_eq_add_neg]

end Label

local notation "D" => closedBall (0 : ℂ) 1

structure EndpointTube (H : ℝ) (E : ℕ) (x : s.Q → ℂ) : Prop where
  away : Real.exp (-H) < ‖spin (x i)‖
  upper : ∀ z, dist z (spin (x i)) ≤ Real.exp (-H) →
    ∀ a ∈ s.support c, ‖spin (dot a (coordinateLog i x z))‖ < 1
  land : ∀ z, dist z (spin (x i)) ≤ Real.exp (-2*H) →
    s.GradedGLBounds H E (s.flag c (coordinateLog i x z)) ∧
    s.Close H (s.flag c (coordinateLog i x z)) (s.flag c x)

/-- Sufficient disk conditions at a nominal query. -/
structure DiskWitness (ε H : ℝ) (E : ℕ) (x y : s.Q → ℂ) (z : ℂ)
    (ℓ : ℂ → s.Q → ℂ) (W : ℂ → s.SheetLogFamily N) : Prop where
  reg : s.AnalyticSheetTransport c ℓ W
  trims : ∀ t ∈ D, s.GradedGLBounds H E (s.flagOfMoments c (ℓ t) (s.continuedMoments (ℓ t) (W t)))
  along : ∀ t ∈ D, EqOutside i (ℓ t) y
  start : ℓ 0 = coordinateLog i y z
  init : ∀ a ∈ s.support c, W 0 a = principalSheetLog (dot a (ℓ 0))
  away : ∀ t ∈ D, Real.exp (-5*H) < dist (spin (ℓ t i)) (spin (x i))
  hit : circleMeasure.real {t : Circle |
    Real.exp (-4.25*H) ≤ dist (spin (ℓ t i)) (spin (x i))} ≤ ε

/-- Compatibility between a label and a nominal disk. -/
structure LabelCompatible {s : Shape} {c : s.Code} {i : s.Q}
    (L : s.Label c i N) (ε H : ℝ) (x : s.Q → ℂ)
    (ℓ : ℂ → s.Q → ℂ) (W : ℂ → s.SheetLogFamily N) : Prop where
  bad : circleMeasure.real L.goodᶜ ≤ ε
  near : ∀ t ∈ L.good, dist (spin (ℓ t i)) (spin (x i)) < Real.exp (-4*H)
  log : ∀ t ∈ L.good, ℓ t = coordinateLog i x (spin (ℓ t i)) + Pi.single i (L.d t : ℂ)
  principalSheetLog : ∀ t ∈ L.good, ∀ p : s.Sheet c i (ZMod N),
    W t p.1 p.2 = principalSheetLog (dot p.1 (ℓ t)) p.2 + (L.wind t p : ℂ)

variable {s c i} {ε H : ℝ} {E : ℕ} {x y : s.Q → ℂ} {z : ℂ}
  {ℓ : ℂ → s.Q → ℂ} {W : ℂ → s.SheetLogFamily N}

lemma DiskWitness.stationary (h : s.DiskWitness c i ε H E x y z ℓ W)
    {a} (ha : a ∈ s.support c) (hs : a i = 0) {t} (ht : t ∈ D) :
    W t a = principalSheetLog (dot a (ℓ t)) := by
  have hs' (t) (ht : t ∈ D) : dot a (ℓ t) = dot a (ℓ 0) := by
    rw [dot_sum, dot_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj, hs]
    rw [h.along t ht j hj, h.along 0 (by simp) j hj]
  rw [hs' t ht, ← h.init a ha]
  exact funext fun b => h.reg.sheet_stationary ha hs' b ht

lemma DiskWitness.test (h : s.DiskWitness c i ε H E x y z ℓ W)
    {L : s.Label c i N} (hL : LabelCompatible L ε H x ℓ W)
    (hH : 0 < H) (hx : s.EndpointTube c i H E x) (hy : s.EndpointTube c i H E y)
    (hz : dist z (spin (y i)) ≤ Real.exp (-2*H)) :
    HasHorizontalDisk ε H E x y L := by
  refine ⟨hL.bad, (fun t => s.flagOfMoments c (ℓ t) (s.continuedMoments (ℓ t) (W t))),
    h.reg.horizontal, h.trims, ?_, ?_⟩
  · have hu : ∀ a ∈ s.support c, ‖spin (dot a (ℓ 0))‖ < 1 := by
      rw [h.start]
      exact hy.upper z (hz.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [flagOfMoments_continuedMoments_standardSheetLogs _ _ _ (fun a ha => congrFun (h.init a ha))
      (fun a ha => h.reg.slack a ha _ (by simp)) hu, h.start]
    exact (hy.land z hz).2
  · intro t ht
    have hn := (hL.near t ht).le
    obtain ⟨htr,hcl⟩ := hx.land _ (hn.trans (Real.exp_le_exp.mpr (by linarith)))
    have hm : (t : ℂ) ∈ D := by simp
    exact ⟨_, htr, hcl, L.integralTransport t, L.integralTransport_jump t,
      L.integralTransport_step t _ (hL.log t ht) (hL.principalSheetLog t ht)
        (fun _ ha hs => h.stationary ha hs hm)
        (fun a ha => h.reg.slack a ha _ hm)
        (hx.upper _ (hn.trans (Real.exp_le_exp.mpr (by linarith))))⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
