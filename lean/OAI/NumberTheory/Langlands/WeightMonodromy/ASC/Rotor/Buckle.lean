module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Clasp
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Duo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Glow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
public import OAI.NumberTheory.Langlands.FlagNeutral
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Solar.SunBridge
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Taut
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Ice
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.PatternEq
import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! # Pinning by a cancelling octave -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Combinatorics.Langlands

open ArithmeticIntersections Arith GaloisReciprocity

open EN Passive

variable {R : Arith} [Ambient R] [HaveSun] [R.Full]
    {N : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky finiteKit R} (G : GLift N) [G.Good]
    {p : Bool → R.Place} (hp : Distinct p) (unit : ∀ i, (p i).weight = 1)
    {P ℓ m : ℕ} {q : Family (N.loc (p false))}

include hp unit

/-- Cost transfer via printed-reference minimization. -/
private theorem tune [EmJointTheorem] [HaveMinimize]
    {D : ALab finiteKit} {T : ℝ} (ok : FamilyOK P ℓ m T q)
    (kill : Killed (ℓ ^ m) D) (t : ℝ) :
    let cost := (R.setup p).cost clef
      ((G.world p 1).refs (octave (N.world p) q T D))
    (∀ x, 0 ≤ cost x) ∧ cost (G.gen 1 (anchor N.gen D.lab t)) = 0 := by
  have : N.Blue := GLift.Sound.blue G
  let := Sky.Good.good_world (N := N) p hp
  have th := HaveMinimize.strong (R := R) inferInstance p hp
  let := th.cone
  let z := octave (N.world p) q T D
  let w := (G.world p 1).refs z
  have mn : IsHN ((R.setup p).cost clef w) ((R.setup p).minimizer clef w) :=
    (th.goodHeight (G.neutral 1 D.lab)).isHN_aug (clef_valid _ unit) w

  have m0 : (R.setup p).minimizer clef w = 0 := by
    rw [← GLift.Good.mapsMin (G := G) p hp 1 (clef_valid _ unit) z,
      minimizer_octave (N.world p) ok unit kill, (G.world p 1).gen.map_zero]
  rw [m0] at mn
  constructor
  · intro x
    simpa using mn.support x
  · calc
      _ = ↑((1 : PosReal).val) * (N.world p).cost clef z (anchor N.gen D.lab t) :=
        (G.ok p 1).cost z _
      _ = 0 := by
        rw [thermal_octave (N.world p) ok unit kill, mul_zero]

variable {K : GField} {I : Type} [Finite I] (r : Recipe K.G I)

theorem buckle [EmJointTheorem] [HaveMinimize] [LMS.JTheory.{0}]
    [FlagLayerTheorem.{0}] [FormComplete R]
    (hc : G.weather.Valid)
    {τ : ℝ} (ok : FamilyOK P ℓ m (τ * r.theta) q) (live : Live r ℓ m)
    (pos : 0 ≤ r.theta)
    {l : ∀ i, Halo (p i)} (glow : ∀ i, Glow (p i).canSun (l i)) :
    Duo (G.regs 1).valid_mount G.weather l r (pins G p r q (τ * r.theta)) τ := by
  let z := pins G p r q (τ * r.theta)
  let A := G.row 1 r.Hot
  have th := HaveMinimize.strong (R := R) inferInstance p hp
  obtain ⟨nn, zero⟩ := tune G hp unit (D := hub r) ok live.kill (-r.theta)
  obtain ⟨nonpos, top, cut⟩ := taut hp unit th glow A (G.neutral ..) (G.dim ..)
    (fun i => (z i).hot) nn _ zero
  rw [← sew_hot z] at nonpos top cut
  refine ⟨?_, ?_, pins_latch G p r ok live, ?_, ?_⟩
  · constructor
    · rwa [Bundle.d_form, Bundle.d_top, EReal.coe_eq_zero] at top
    · simp only [Bundle.d_form] at nonpos
      exact nonpos
  · intro s
    have h := cut s
    change (sew z).hot.bundle.form.d ((G.flag 1 (anchor N.gen r.Hot (-r.theta))).ge s) = 0 at h
    rw [Bundle.d_form, ← send_thermal, ge_send] at h
    exact h
  · intro d
    exact pins_quiet G p r ok live hc _ d pos
  intro d

  let t := -(τ * r.theta)
  have eq : (pins G p r q (τ * r.theta) true).hot =
      ice (G.regs 1).valid_mount (p true).canSun (G.weather.thermal r.Hot t) := by
    rw [ice, send_thermal]
    change _ = (p true).canSun ((G.row 1 r.Hot).ofScore (G.flag ..))
    unfold GLift.flag
    rw [Row.ofScore_toScore, GLift.Good.solar, EN.Solar.map_anchor]
    rfl
  rw [eq]
  apply ice_keeps _ _ (glow true)
  intro X x y
  rw [← LMS.Solar.sunMap_J]
  exact ((p true).canSun.sunMap X).pairing_le_J_map x y

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
