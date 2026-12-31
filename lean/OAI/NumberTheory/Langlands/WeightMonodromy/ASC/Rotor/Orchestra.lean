module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Buckle
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Playbill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.PatternEq

/-! # The concert: paying for a twist via the physical sensor -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open ArithmeticIntersections Arith GaloisReciprocity

open Winding Mixed Meters EN Passive

variable [HaveSun] {B : Base} [Ambient B.R] [B.Valid]
  {T : PlaceTower}
  {N : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky finiteKit B.R}
  (G : GLift N) [G.Good]
  {M : Sky.Screen B N (Physical.script T)}
  {p : Bool → Nat.Primes} {l : ∀ i, Halo (ends B p i)}
  (glow : ∀ i, Glow (ends B p i).canSun (l i))
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : ZpMatRep ℓ (AbsGal ℚ) ι}
  {K : GField} {I : Type} [Finite I] {r : Recipe K.G I}

private theorem is_markers (rate : HasRate N.gen 1) :
    pattern (G.regs 1).valid_mount G.weather = markers G :=
  pattern_eq G rate

private abbrev sensorAt (M : Sky.Screen B N (Physical.script T))
    (a : Nat.Primes) (e n : ℕ) (t : ℝ) :=
  sensor (Physical.model (M.prime a)) e n t

include glow

omit [G.Good] [Fact ℓ.Prime] in
private theorem charge_ticks (d : Drum B.R K) (i : I) (n : ℕ) (t : ℝ) :
    d.bell (M := (G.regs 1).mount) (l false)
      (pins G (ends B p) r (sensorAt M (p false) ℓ n t) t false).hot
      (.left r.Hot (r.Phase i)) =
    (ends B p false).canSun.ticks (d.row * G.row 1 (r.Hot.prod (r.Phase i)))
      ((ends B p false).system.mul 0 (seat G M (p false) ℓ n t (hub r) (tip r i))) := by
  funext u
  rw [Drum.bell, route_left, Halo.fee, glow, seat, Print.map_tens, Print.map_zero]
  rfl

private theorem bill {s : Spindle B.R} {b : ℝ}
    (rate : HasRate N.gen 1)
    (pay : PaymentLaw ρ b s G M) (n : ℕ) (t : ℝ)
    (d : Drum B.R K) (wire : d.toEpochWire = stage s K d.w) (i : I) :
    WindPay (pattern (G.regs 1).valid_mount G.weather) ρ b (p false) K d.w d.bundle d.slot
      n t (hub r) (tip r i) (ends B p false).canSpec.loss
      (d.bell (l false)
        (pins G (ends B p) r (sensorAt M (p false) ℓ n t) t false).hot
        (.left r.Hot (r.Phase i))) := by
  rw [charge_ticks G glow]
  intro L a safe
  unfold pattern tap
  simp only [send_tag G rate]

  simp only [one_div]
  cases d with
  | mk wire₀ w pos band slots =>
    change wire₀ = stage s K w at wire
    subst wire₀
    have hx : 0 < (stage s K w).bundle.rank := by rw [slots.rank, one_mul]; exact pos
    intro W I' hi aa ff hf
    exact (pay (p false) K pos hx n t _ _).1 safe I' hi hf

variable [SensorAPI] [EmJointTheorem] [HaveMinimize] [FlagLayerTheorem.{0}]
    [FormComplete B.R] [LMS.JTheory.{0}]

private theorem duoPay {s : Spindle B.R} {b : ℝ}
    (hp : Distinct (ends B p)) (unit : ∀ i, (ends B p i).weight = 1)
    (rate : HasRate N.gen 1)
    (pay : PaymentLaw ρ b s G M)
    (model : (Physical.model (M.prime (p false))).Valid 1)
    (n : ℕ) (live : Live r ℓ n) (theta : 0 < r.theta)
    (τ : ℝ) (pos : 0 < τ) :
    Duet s (G.regs 1).valid_mount G.weather ρ l b n r τ := by
  let := G.blue
  let := Sky.Good.good_world (N := N) (ends B p) hp
  have : Control (N.loc (ends B p false)) :=
    GoodWorld.controlLoc (W := N.world (ends B p)) false
  have : Split (N.loc (ends B p false)) :=
    GoodWorld.splitLoc (W := N.world (ends B p)) false
  have ok : FamilyOK (p false).val ℓ n _ (sensorAt M (p false) ℓ n (τ * r.theta)) :=
    SensorAPI.ok _ model live.n_pos (mul_pos pos theta)
  exact ⟨_, buckle G hp unit r (G.valid_weather rate) ok live theta.le glow,
    bill G glow rate pay n (τ * r.theta)⟩

theorem orchestra [WindPayAPI] [WindCostAPI]
    {s : Spindle B.R} (hs : s.Valid B.pal Set.univ 1)
    {fl : Flow B s} (hf : fl.Good T)
    (vm : M.Valid Set.univ Physical.rate 1)
    (model : (Physical.model (M.prime (p false))).Valid 1)
    (joint : Marking.Joint (fl.marking T ⊔ M.mark G Physical.stencil))
    (hp : Distinct (ends B p)) (unit : ∀ i, (ends B p i).weight = 1)
    (inp : Interpolable ρ) :
    Concert s (G.regs 1).valid_mount G.weather ρ l := by
  obtain ⟨a, _, wc⟩ := WindCostAPI.windCost ρ inp ⊥
  obtain ⟨b, _, wp⟩ := WindPayAPI.windPay ρ inp
  have rate : HasRate N.gen 1 := vm.rate_eq
  refine ⟨a, b, ?_, ?_⟩
  · rw [is_markers G rate]
    exact wc hs hf inferInstance vm joint
  intro K n I _ r
  exact duoPay G glow hp unit rate (wp hs hf inferInstance vm joint) model n

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
