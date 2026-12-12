module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Phase
public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Affine
import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.MaskCost

/-!
# Exchange gauges

Each position determines a gauge on the joint clocks. It depends on
the chart (high or low). We establish how it's transported, for
simple commands (the exact moves), loop commands (each move as in
the gate model, possibly noisy), and the final central
displacements.

We work at a fixed stage of the asymptotic parameters and allow
an arbitrary integral choice of outer covectors `η`. Their
selection along with concrete charts and jumps will happen in
the final application to projected comparisons.

Paper 6 §i19–21.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map
open Bridge NumberField Pace Filter

set_option maxSynthPendingDepth 4

/-! ## Clock representation -/

namespace Position

variable {I C d : Type} [Fintype I] [Fintype C] [Fintype d]
variable [DecidableEq I] [DecidableEq C] [DecidableEq d]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (p : Panel d C R) (k : Clock I C d) (η : Matrix d I R)

/-- On joint clocks, slice-wise pullback with fixed outer covectors. -/
def act : Matrix k.Idx k.Idx R :=
  k.aff (p.L I) (p.drift η)

theorem act_mul {p : Panel d C R} (hp : p.Admissible) (q : Panel d C R) :
    (p * q).act k η = p.act k η * q.act k η := by
  unfold act
  rw [Clock.aff_mul k q.L_upper, L_mul q hp, drift_mul q hp]

@[simp] theorem act_one : (1 : Panel d C R).act k η = 1 := by simp [act]

theorem map_act (f : R →+* S) :
    (p.act k η).map f = (map f p).act k (η.map f) := by
  unfold act
  rw [Clock.aff_map, map_L, map_drift]

theorem act_yStep (g : GL d R) :
    (yStep C g).act k η = k.yLift (fun _ => g.valᵀ) := by
  rw [act, L_yStep, drift_yStep]
  rfl

theorem act_central (x : Matrix d C R) :
    (central x).act k η = k.shift ((central x).drift η) := by
  rw [Clock.shift_eq, act, L_central]

def gauge (hp : p.Admissible) : Clock.Gauge I C d R :=
  Clock.Gauge.ofAffine (v := p.drift η) (w := p⁻¹.drift η)
    p.L_upper p⁻¹.L_upper
    (by rw [← L_mul p hp.inv, inv_mul_cancel, L_one])
    (by rw [← drift_mul p hp.inv, inv_mul_cancel, drift_one])

theorem gauge_g (hp : p.Admissible) : (p.gauge η hp).g k = p.act k η := rfl

end Position

/-! ## Gauges at position labels -/

open Arith Position
open Seed (Cells)

abbrev Emb := qbar →+* ℂ
abbrev inclusion : Emb := algebraMap qbar ℂ
abbrev IntPoly (L : ℕ) := MvPolynomial (Vars L) ℤ

variable {K d : Type} [Field K] [Fintype d] [DecidableEq d]

/-- Exchange setup. -/
structure Stage (A : Arm K d) (L U V H : ℕ) [NeZero V] where
  i : RootI K
  v : InfinitePlace K
  T : Atlas (tier A.grade) (Cells L) U V H
  outer : Matrix d (Samples L) (IntPoly L)

namespace Stage

variable {A : Arm K d} {L U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H) (σ : Emb) (a : Label d (Cells L) V)

def η : Matrix d (Samples L) (Poly L) :=
  S.outer.map (MvPolynomial.map (Int.castRingHom ℂ))

/-- Change of modular frame, high to low. -/
def orient : GL d (ZMod V) := (A.orient_unit S.v σ V).unit

@[simp] theorem orient_inclusion : S.orient inclusion = 1 := Units.ext (A.orient_high ..)

def Nice (t : ℕ) (a : Label d (Cells L) V) : Prop :=
  S.T.Good t (transport (S.orient σ) a)

variable {S σ a} in
theorem nice_mono {s t : ℕ} (h : s ≤ t) (ha : S.Nice σ t a) :
    S.Nice σ s a := Interior.mono ha h

/-- Integral tile in a given frame. -/
def lift : Panel d (Cells L) ℤ :=
  tile S.T.tiling (transport (S.orient σ) a)

theorem admissible_lift : (S.lift σ a).Admissible := admissible_tile ..

include S in
theorem horizon : 1 ≤ H := le_trans (by decide) S.T.two_le

theorem nice_inclusion_pack [NeZero U] (c : S.T.Coarse)
    (j : Carrier d (Cells L) U) {t : ℕ} (ht : t < H) :
    S.Nice inclusion t (S.T.pack c j) := by
  simpa only [Nice, orient_inclusion, transport_one] using S.T.pack_good c j ht

/-- Interiority is abundant even after changing modular frame. -/
theorem rare_not_nice {M : ℕ} (h : M * Fintype.card (Cells L) ≤ H) :
    Rare M (fun a => ¬ S.Nice σ H a) :=
  (S.T.rare_not_good h).equiv (transport (S.orient σ)).toEquiv

variable [NumberField K]

def place : InfinitePlace K := S.i.move S.v σ

@[simp] theorem place_inclusion : S.place inclusion = S.v :=
  RootI.move_algebraMap ..

def frame : GL d ℂ := (A.cmp.unit (S.place σ)).unit

/-- de Rham position for integral position in this chart. -/
def dR : Panel d (Cells L) ℤ →* Panel d (Cells L) (Poly L) :=
  (Position.map MvPolynomial.C).comp
    ((transport (S.frame σ)).toMonoidHom.comp (Position.map (Int.castRingHom ℂ)))

variable (p : Panel d (Cells L) ℤ)

theorem dR_apply :
    S.dR σ p = Position.map MvPolynomial.C
      (transport (S.frame σ) (Position.map (Int.castRingHom ℂ) p)) := rfl

variable {p} in
theorem admissible_dR (hp : p.Admissible) : (S.dR σ p).Admissible :=
  ((hp.map _).transport (S.frame σ)).map _

variable (k : StageClock L d)

/-- Clock image. -/
def image : Matrix k.Idx k.Idx (Poly L) :=
  (S.dR σ p).act k S.η

variable {p} in
theorem image_mul (hp : p.Admissible) (q : Panel d (Cells L) ℤ) :
    S.image σ (p * q) k = S.image σ p k * S.image σ q k := by
  unfold image
  rw [map_mul, act_mul _ _ (S.admissible_dR σ hp)]

/-- Our gauge at each label. -/
def gauge : StageGauge L d :=
  (S.dR σ (S.lift σ a)).gauge S.η (S.admissible_dR σ (S.admissible_lift σ a))

theorem gauge_g : (S.gauge σ a).g k = S.image σ (S.lift σ a) k := rfl

def Bounded (p : Pace L) : Prop :=
  ∀ a, GaugeBound p (aMask p d) (S.gauge inclusion a) ∧
       GaugeBound p (cMask p d) (S.gauge inclusion a)

theorem eventually_bounded : ∀ᶠ p in fast L, S.Bounded p := by
  unfold Bounded
  rw [eventually_all]
  intro a
  let g := S.dR inclusion (S.lift inclusion a)
  have hg : g.Admissible := S.admissible_dR inclusion (S.admissible_lift inclusion a)
  have h (k : Pace L → StageClock L d) (hk : LightMask k) :
      ∀ᶠ p in fast L, GaugeBound p (k p) (S.gauge inclusion a) :=
    hk.gaugeBound g.L_upper g⁻¹.L_upper
      (by rw [← L_mul g hg.inv, inv_mul_cancel, L_one])
      (by rw [← drift_mul g hg.inv, inv_mul_cancel, drift_one])
  exact (h _ (light_aMask L d)).and (h _ (light_cMask L d))

/-! ## Step rule -/

/-- A move `a → b` accompanied by a linear operator is paid for
by the gauge increment and transports interiority. -/
def Traverses (a b : Label d (Cells L) V) {k : StageClock L d}
    (M : Matrix k.Idx k.Idx (Poly L)) : Prop :=
  ∀ t, S.Nice σ (t + 1) a →
    S.Nice σ t b ∧ M * (S.gauge σ a).g k = (S.gauge σ b).g k

theorem traverses_one : S.Traverses σ a a (k := k) 1 :=
  fun t ha => ⟨nice_mono (Nat.le_succ t) ha, one_mul _⟩

variable {S σ a p} in
theorem traverses_step {b : Label d (Cells L) V}
    (hp : p.Small (tier A.grade) U H)
    (he : transport (S.orient σ) b = reduce V p * transport (S.orient σ) a) :
    S.Traverses σ a b (S.image σ p k) := by
  intro t ha
  obtain ⟨htile, hb⟩ := step S.T.adequate hp ha
  rw [← he] at htile hb
  change S.lift σ b = p * S.lift σ a at htile
  refine ⟨hb, ?_⟩
  rw [gauge_g, gauge_g, htile, image_mul _ _ _ (admissible_upper _ hp.upper)]

/-! ## Simple steps

We implement the simple commands by their direct action,
without changing frame. -/

def direct : Matrix k.Idx k.Idx (IntPoly L) :=
  (Position.map (Int.castRingHom _) p).act k S.outer

private theorem map_int {R W : Type*} [CommRing R] [CommRing W] (f : R →+* W) :
    Position.map f (Position.map (Int.castRingHom _) p) = Position.map (Int.castRingHom _) p := by
  ext <;> simp

omit [NumberField K] in
theorem map_direct :
    (S.direct p k).map (MvPolynomial.map (Int.castRingHom ℂ)) =
      (Position.map (Int.castRingHom _) p).act k S.η := by
  rw [direct, map_act, map_int]
  rfl

variable (cmd : Simple A) (x : Phase d (Cells L))

theorem dR_simple :
    S.dR σ (cmd.step x) = Position.map (Int.castRingHom _) (cmd.step x) := by
  rw [dR_apply, cmd.stable _ (fun _ h => A.fixed h (S.place σ)), map_int]

variable {x} in
theorem traverses_simple (hb : cmd.bound ≤ H) (hx : ∀ i c, (x i c).natAbs ≤ U) :
    S.Traverses σ a (reduce V (cmd.step x) * a)
      ((S.direct (cmd.step x) k).map (MvPolynomial.map (Int.castRingHom ℂ))) := by
  rw [map_direct, ← S.dR_simple σ]
  refine traverses_step k (cmd.small hb hx) ?_
  rw [map_mul, reduce, cmd.stable _ (fun _ h => A.orient_fixed h S.v σ V)]

section
open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

def SmallBound (p : Pace L) : Prop :=
  ∀ q : Panel d (Cells L) ℤ, q.Small (tier A.grade) U H →
    ‖(S.direct q (aMask p d)).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ Real.exp p.light

omit [NumberField K] in
theorem eventually_smallBound : ∀ᶠ p in fast L, S.SmallBound p := by
  let s := {q : Panel d (Cells L) ℤ | q.Small (tier A.grade) U H}
  have : s.Finite := by
    let up {n : ℕ} {x : ℤ} (h : x.natAbs ≤ n) : ↥(Set.Icc (-(n : ℤ)) (n : ℤ)) :=
      ⟨x, by rw [Set.mem_Icc]; omega⟩
    refine Finite.of_injective (fun q : s =>
      ((fun i j => up (q.property.lin i j)), fun i c => up (q.property.off i c))) ?_
    intro q r e
    exact Subtype.ext (Position.ext
      (Units.ext (Matrix.ext fun i j => congrArg (fun z => (z.1 i j).val) e))
      (Matrix.ext fun i c => congrArg (fun z => (z.2 i c).val) e))
  unfold SmallBound
  refine (eventually_all_finite this).mpr (fun q _ => ?_)
  simp_rw [map_direct]
  exact ((light_aMask L d).aff _ _).bound_one

end

/-! ## Loop steps -/

theorem image_loop (p : Pace L) (g : GL d ℤ) :
    S.image σ (yStep (Cells L) g) (aMask p d) =
      (Loop.action A (S.place σ) p g).map MvPolynomial.C := by
  rw [image, dR_apply, map_yStep, transport_yStep, map_yStep, act_yStep,
    Loop.action, Clock.yLift_map]
  congr 1
  have e : Loop.dR A (S.place σ) g =
      (S.frame σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g * (S.frame σ)⁻¹).val := by
    simp [Loop.dR, frame]
  rw [e]
  rfl

omit [NumberField K] in
theorem orient_step (g : GL d ℤ) :
    S.orient σ * Loop.step A S.v V σ g * (S.orient σ)⁻¹ = Loop.reduce V g := by
  unfold orient Loop.step; group

variable (p' : Pace L)

theorem traverses_loop {g : GL d ℤ} (hg : Loop.Allowed A H g) :
    S.Traverses σ a (yStep _ (Loop.step A S.v V σ g) * a)
      ((Loop.action A (S.place σ) p' g).map MvPolynomial.C) := by
  rw [← S.image_loop σ]
  refine traverses_step _ (small_yStep S.horizon hg.1 hg.2) ?_
  rw [map_mul, transport_yStep, S.orient_step, reduce, map_yStep]
  rfl

theorem traverses_loop_high {g : GL d ℤ} (hg : Loop.Allowed A H g) :
    S.Traverses inclusion a (yStep _ (Loop.reduce V g) * a)
      ((Loop.action A S.v p' g).map MvPolynomial.C) := by
  simpa only [place_inclusion, inclusion, Loop.step_high] using S.traverses_loop inclusion a p' hg

/-! ## Final displacement

An output label followed by a central displacement, used instead of
the original label, effectively inserts a scalar-clock shift.

For formulas it is convenient to work with the **negative** of the
label displacement. That is: the original label is obtained from
the new one by a central shift `x`. -/

/-- Vector of the effective scalar shift, in terms of a central
displacement of the lift. -/
def displacement (x : Matrix d (Cells L) ℤ) :
    Clock.Alphabet (Samples L) (Cells L) d → Poly L :=
  let y := (A.cmp.mat (S.place σ) * x.map (Int.castRingHom ℂ)).map MvPolynomial.C
  fun z => fromRows (yᵀ * S.η) (0 : Matrix d (Samples L) (Poly L)) z.1 z.2

theorem image_central (x : Matrix d (Cells L) ℤ) :
    S.image σ (central x) k = k.shift (S.displacement σ x) := by
  rw [image, dR_apply, map_central, transport_central, map_central, act_central, drift_central]
  rfl

variable {S σ a} {b : Label d (Cells L) V} {z : Matrix d (Cells L) ℤ}

theorem shift_of_lift (h : S.lift σ a = central z * S.lift σ b) :
    (S.gauge σ a).g k =
      (S.gauge σ b).g k * k.shift (S.displacement σ z) := by
  rw [gauge_g, gauge_g, h, ← (S.admissible_lift σ b).central_comm,
    S.image_mul σ k (S.admissible_lift σ b), image_central]

/-- High shift. The displacement is small, so lifts exactly
on packed labels (which are interior). -/
theorem shift_high (h : a = reduce V (central z) * b)
    (hb : S.Nice inclusion 1 b) (hz : ∀ i c, (z i c).natAbs ≤ U) :
    (S.gauge inclusion a).g k =
      (S.gauge inclusion b).g k * k.shift (S.displacement inclusion z) := by
  have hs := small_central (b := A.grade) S.horizon
    (fun i c => (hz i c).trans (Nat.le_mul_of_pos_right _ S.horizon))
  apply shift_of_lift
  simp only [Nice, orient_inclusion, transport_one] at hb
  simp only [h, lift, orient_inclusion, transport_one]
  exact (step (t := 0) S.T.adequate hs hb).1

variable (S σ)

/-- Low shift. After reorienting, displacement is still central
but need not be small. It lifts to some bounded central shift,
which can depend on the label. No interiority requirement here. -/
theorem shift_low (h : a = reduce V (central z) * b) :
    ∃ y : Matrix d (Cells L) ℤ, (∀ i c, (y i c).natAbs ≤ V) ∧
      (S.gauge σ a).g k =
        (S.gauge σ b).g k * k.shift (S.displacement σ y) := by
  let x := (S.orient σ).val * z.map (Int.castRingHom _)
  obtain ⟨y, hy, he⟩ := central_tile S.T.tiling (fun i => S.T.full _ rfl)
    x (transport (S.orient σ) b)
  refine ⟨y, hy, shift_of_lift _ ?_⟩
  rw [lift, h, map_mul, reduce, map_central, transport_central]
  exact he

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
