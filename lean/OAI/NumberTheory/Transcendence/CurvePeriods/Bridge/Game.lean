module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Amp
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Joint
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Spec

/-!
# Bridge protocol and its high and low readings

We now combine amplification, exchange, and local clock transitions.

A script calls an exchange gate once in each summand (active track).
After this call, the script follows up with a toll and a joint-clock
operation; movement on the deck in this follow-up must respect
prescribed position moves. A scripted run can be taken over any
polynomial coefficient ring.

Here we describe complex scripts reproducing the desired high-side
deformation up to an amplified fault remnant (when using the high
model of exchange). We also show how any suitably behaved script
composes with a regular low model of exchange for recovery via
the next scalar register.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

/-! ## Script -/

section
variable (t p Y)

abbrev Front := K₀ p Y × (t.Head p × t.Code L)
abbrev Rear := K₁ p Y × (t.Head p × t.Code L)
abbrev Fore := K₀ p Y × t.Deck p
abbrev Aft := K₁ p Y × t.Deck p
abbrev Call (s : ℕ) := Key p s × (SlowOps p Y × t.Head p × t.Head p)

abbrev Format (s : ℕ) [NeZero (M p)] : Shape :=
  stockShape p s Y (t.bundle p)

/-- Knobs for scripting a run over an arbitrary ring. -/
structure Script (s : ℕ) (P : Type) where
  /-- From the through-wire label, feed tracks. -/
  send : Matrix (t.Tracks L) (t.Code L) P
  /-- Recover that label from tracks. -/
  read : Matrix (t.Code L) (t.Tracks L) P
  /-- Clock operation before entering the exchange. -/
  pre : t.Pos → Matrix (K₀ p Y) (K₀ p Y) P
  /-- Clock operation on exit. -/
  exit : t.Pos → Matrix (K₁ p Y) (K₁ p Y) P
  /-- Movement after exchange. -/
  follow : Rep L → Call t p Y s → Matrix (t.Deck p) (t.Deck p) P
  /-- After follow-up movement, bend the clocks according to
  the destination position and the call. -/
  act : Call t p Y s → t.Pos → Matrix (K₁ p Y) (K₀ p Y) P

end

local notation "GIdx" => t.GateIdx p Y
local notation "𝔽" => Fore t p Y
local notation "𝔸" => Aft t p Y
local notation "𝔹" => Call t p Y s
local notation "𝔻" => t.Deck p

section
variable {P U V : Type}

variable (p)

def localAt [Zero P] (j : Rep L) (A : t.Pos → Matrix U V P) :
    Matrix (U × 𝔻) (V × 𝔻) P :=
  Matrix.blockDiagonal (fun x ↦ A (t.whereAt j x))

theorem localAt_mul [Semiring P] {V' : Type} [Fintype V] (j : Rep L)
    (A : t.Pos → Matrix U V P) (B : t.Pos → Matrix V V' P) :
    localAt p j A * localAt p j B = localAt p j (fun x ↦ A x * B x) :=
  (Matrix.blockDiagonal_mul ..).symm

theorem localAt_one [Semiring P] [DecidableEq U] (j : Rep L) :
    localAt p j (fun _ : t.Pos ↦ (1 : Matrix U U P)) = 1 :=
  Matrix.blockDiagonal_one

end


section
variable {P : Type} [CommSemiring P] (j : Rep L)

def activeSplit : 𝔽 ≃ GIdx × t.Rest L :=
  ((Equiv.refl _).prodCongr (t.layer p j)).trans (Equiv.prodAssoc ..).symm

/-- Play a gate on the active track. -/
def play (A : Matrix GIdx GIdx P) : Matrix 𝔽 𝔽 P :=
  (A ⊗ₖ (1 : Matrix (t.Rest L) (t.Rest L) P)).submatrix (activeSplit j) (activeSplit j)

omit [Fintype Y] [DecidableEq Y] in
theorem play_add (A B : Matrix GIdx GIdx P) :
    play j (A + B) = play j A + play j B := by
  rw [play, Matrix.add_kronecker]; rfl

omit [Fintype Y] [DecidableEq Y] in
theorem play_apply (A : Matrix GIdx GIdx P) (x y) :
    play j A x y = if (activeSplit j x).2 = (activeSplit j y).2 then
      A (activeSplit j x).1 (activeSplit j y).1 else 0 := by
  simp [play, Matrix.one_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem play_cut (A : Matrix GIdx GIdx P) (x y) :
    cut (play j A) x y = if (t.layer p j x).2 = (t.layer p j y).2 then
      cut A (t.layer p j x).1 (t.layer p j y).1 else 0 := by
  apply Matrix.ext
  intro k l
  rw [cut_apply, play_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split <;> rfl

omit [Fintype Y] in
theorem play_put (X : Matrix (t.Slot p) (t.Slot p) P) :
    play (Y := Y) j ((1 : Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ X) =
      (1 : Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ t.put j X := by
  apply Matrix.ext
  rintro ⟨k,x⟩ ⟨l,y⟩
  rw [play_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, put_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split
  · rfl
  · rw [mul_zero]

end

section
variable {R : Type} [CommRing R]
local notation "𝕡" => MvPolynomial (Vars L) R

def twist (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [DecidableEq Y]
    (j : Rep L) (P : Type) [Semiring P] : Matrix (Aft t p Y) (Aft t p Y) P :=
  1 ⊗ₖ t.spin p j P

namespace Script
variable (S : Script t p Y s (MvPolynomial (Vars L) R))

def feed : Matrix 𝔽 (Front t p Y) 𝕡 :=
  (1 : Matrix _ _ 𝕡) ⊗ₖ ((1 : Matrix _ _ 𝕡) ⊗ₖ S.send)

def drain : Matrix (Rear t p Y) 𝔸 𝕡 :=
  (1 : Matrix _ _ 𝕡) ⊗ₖ ((1 : Matrix _ _ 𝕡) ⊗ₖ S.read)

def finish (j : Rep L) : Matrix (Rear t p Y) 𝔸 𝕡 :=
  S.drain * twist t p Y j 𝕡 * localAt p j S.exit

def step (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) : Matrix 𝔸 𝔽 𝕡 :=
  localAt p j (S.act b) * (toll R p Y e (offsets b.1) ⊗ₖ S.follow j b)

/-- A single term (one choice of the active track). -/
def playOne (e : n ↪ Lane L) (A : Matrix GIdx GIdx 𝕡) (j : Rep L) (b : 𝔹) :
    Matrix (Rear t p Y) (Front t p Y) 𝕡 :=
  S.finish j * (S.step e j b * play j A) * localAt p j S.pre * S.feed

/-- The sum of terms. -/
def playAll (e : n ↪ Lane L) (A : Matrix GIdx GIdx 𝕡) (b : 𝔹) :=
  ∑ j, S.playOne e A j b

theorem playOne_add (e : n ↪ Lane L) (A B : Matrix GIdx GIdx 𝕡) (j : Rep L) (b : 𝔹) :
    S.playOne e (A + B) j b = S.playOne e A j b + S.playOne e B j b := by
  simp only [playOne, play_add, Matrix.mul_add, Matrix.add_mul]

end Script
end

section
variable [NeZero (M p)]
local notation "fmt" => Format t p Y s

def front (a : (fmt).A) (w : (fmt).W) : Front t p Y :=
  (pack₀ a.1 a.2.1, a.2.2, w.2)

def rear (c : (fmt).C) : Rear t p Y :=
  (pack₁ c.1 c.2.1, c.2.2)

/-- From all-call responses to an external tensor. -/
def exportTensor {P : Type} (F : 𝔹 → Matrix (Rear t p Y) (Front t p Y) P) (x : (fmt).Idx) : P :=
  F x.2.2.1 (rear x.2.2.2) (front x.2.1 x.1)

end

/-! ## Going into the gauge frames -/

local notation "𝕡" => Poly L
local notation "A₀" => aMask p Y
local notation "A₁" => cMask p Y

theorem play_gauged (j : Rep L) (G : t.Pos → StageGauge L Y)
    (F : Matrix GIdx GIdx 𝕡) :
    play j (gauged t p G F) =
      localAt p j (fun x ↦ (G x).g A₀) * play j F * localAt p j (fun x ↦ (G x).back A₀) := by
  apply cut_ext
  intro x y
  rw [localAt, localAt, cut_mul_diag, cut_diag_mul, play_cut, play_cut]
  split
  · rw [gauged, cut_mul_diag, cut_diag_mul]
    rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

namespace Script
variable (S : Script t p Y s (Poly L))

section
variable (G : t.Pos → StageGauge L Y)

/-- Modified input operation (enters the gauge frame). -/
def loadAt (x : t.Pos) : Matrix (K₀ p Y) (K₀ p Y) 𝕡 :=
  (G x).back A₀ * S.pre x

/-- Modified finishing operations (from the frame). -/
def unload (j : Rep L) : Matrix (Rear t p Y) 𝔸 𝕡 :=
  S.finish j * localAt p j (fun x ↦ (G x).g A₁)

/-- Step seen between frames. -/
def between (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) : Matrix 𝔸 𝔽 𝕡 :=
  localAt p j (fun x ↦ (G x).back A₁) * S.step e j b * localAt p j (fun x ↦ (G x).g A₀)

theorem gauged_one (F : Matrix GIdx GIdx 𝕡) (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) :
    S.playOne e (gauged t p G F) j b =
      S.unload G j * (S.between G e j b * play j F) * localAt p j (S.loadAt G) * S.feed := by
  rw [playOne, play_gauged, unload, between]
  unfold loadAt
  rw [← localAt_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (localAt _ _ (fun x ↦ (G x).g A₁)), localAt_mul]
  simp only [Clock.Gauge.g_back, localAt_one, Matrix.one_mul]

theorem between_cut (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) (x y : 𝔻) :
    cut (S.between G e j b) x y =
      S.follow j b x y • cross e (offsets b.1) (S.act b (t.whereAt j x))
        (G (t.whereAt j x)) (G (t.whereAt j y)) := by
  unfold between step localAt
  rw [cut_mul_diag, cut_diag_mul, cut_diag_mul, cut_kronecker, cross,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]

end

end Script

namespace Exchange

variable (E : Exchange t p Y e s hi)

/-- Move chosen by the call. -/
def ride (b : 𝔹) : t.Start → t.P :=
  E.move (jump e (offsets b.1))

def route (j : Rep L) (b : 𝔹) (x y : 𝔻) : Prop :=
  t.Ride (E.ride b) (t.whereAt j x) (t.whereAt j y)

theorem scored (b : 𝔹) : t.Scored (E.ride b) :=
  E.score_move _

end Exchange

namespace Script

open Clock

structure Legal (S : Script t p Y s (Poly L)) (E : Exchange t p Y e s hi) : Prop where
  filtered (b x) : Filtered (fee p s) (S.act b x)
  routed (j b) : Routed (E.route j b) (S.follow j b)

theorem Legal.covered (h : Room p s) {S : Script t p Y s (Poly L)}
    {E : Exchange t p Y e s hi} (hS : S.Legal E)
    {T : Matrix n n ℂ} {G : t.Pos → StageGauge L Y} {F : Matrix GIdx GIdx 𝕡}
    (hG : ∀ z a d, ∃ z' : Jump L (s+1) n,
      Displaces t p G (t.start a, d) (E.move z a, d) e T z')
    (hF : ∀ i j, Filtered (added p) (cut F i j))
    (j : Rep L) (b : 𝔹) (x y : 𝔻) :
    Covered e T (s+1) (cut (S.between G e j b * play j F) x y) := by
  rw [cut_mul]
  refine .sum fun v _ ↦ ?_
  rw [between_cut, Matrix.smul_mul]
  by_cases hz : S.follow j b x v = 0
  · rw [hz, zero_smul]; exact .zero
  apply Covered.smul
  apply h.low_cross _ (hS.filtered ..)
  · rw [play_cut]; split
    · exact hF ..
    · exact .zero
  · obtain ⟨a, d, hv, hx⟩ := hS.routed j b hz
    rw [hv, hx]
    exact hG _ a d

end Script

/-! ## High script -/

namespace Exchange

variable (E : Exchange t p Y e s hi)

def order (b : 𝔹) := t.order (E.ride b) b.2.2

def perfect := ideal t p E.G E.X

variable (h : Room p s) (ξ : ℂ)

/-- The high script. -/
def blueprint (E : Exchange t p Y e s hi) (h : Room p s) (ξ : ℂ) :
    Script t p Y s (Poly L) where
  send := (t.sendCode L ξ).map C
  read := (t.readCode L ξ).map C
  pre x := (E.G x).g A₀
  exit x := (E.G x).back A₁
  follow j b := (t.post j E.X (E.order b)).map C
  act b x := h.coat b.1 b.2.1 (E.G x)

theorem legal : (E.blueprint h ξ).Legal E where
  filtered _ _ := h.filtered_coat ..
  routed _ _ := (t.post_ride ..).map C (map_zero _)

theorem load (x : t.Pos) : (E.blueprint h ξ).loadAt E.G x = 1 :=
  (E.G x).back_g _

theorem unload (j : Rep L) :
    (E.blueprint h ξ).unload E.G j =
      (E.blueprint h ξ).drain * twist t p Y j 𝕡 := by
  rw [Script.unload, Script.finish, Matrix.mul_assoc, localAt_mul]
  have hg : (fun x ↦ (E.blueprint h ξ).exit x * (E.G x).g A₁) = fun _ ↦ 1 :=
    funext fun x ↦ (E.G x).back_g _
  rw [hg, localAt_one, Matrix.mul_one]

theorem between (j : Rep L) (b : 𝔹) :
    (E.blueprint h ξ).between E.G e j b =
      h.swing e hi b.1 b.2.1 ⊗ₖ (E.blueprint h ξ).follow j b := by
  apply cut_ext
  intro x y
  rw [Script.between_cut, cut_kronecker]
  by_cases hz : (E.blueprint h ξ).follow j b x y = 0
  · rw [hz, zero_smul, zero_smul]
  refine congrArg (_ • ·) (h.high_cross b.2.1 ?_)
  obtain ⟨a, d, hy, hx⟩ := (E.legal h ξ).routed j b hz
  rw [hy, hx]
  exact E.displaces _ a d

/-- Target response with any deck operator. -/
def response (E : Exchange t p Y e s hi) (h : Room p s) (ξ : ℂ) (b : 𝔹) :
    Matrix 𝔻 𝔻 ℂ →+ Matrix (Rear t p Y) (Front t p Y) 𝕡 where
  toFun Q := (E.blueprint h ξ).drain * (h.swing e hi b.1 b.2.1 ⊗ₖ Q.map (C (σ := Vars L))) *
    (E.blueprint h ξ).feed
  map_zero' := by simp
  map_add' Q Q' := by simp [Matrix.map_add _ (map_add _), Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]

theorem perfect_one (j : Rep L) (b : 𝔹) :
    (E.blueprint h ξ).playOne e E.perfect j b =
      E.response h ξ b (t.earned j E.X (E.order b)) := by
  rw [perfect, ideal, Script.gauged_one, funext (E.load h ξ), localAt_one, Matrix.mul_one,
    unload, between, play_put, twist, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc (E.blueprint h ξ).drain, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [response, AddMonoidHom.coe_mk, ZeroHom.coe_mk, earned, Matrix.map_mul, Matrix.map_mul,
    spin_map, put_map]
  rfl

theorem perfect_all (b : 𝔹) :
    (E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b) =
      -E.response h ξ b (t.remnant E.X (E.order b) (Fin.last _)) := by
  simp only [Script.playAll, perfect_one, ← map_sum, telescope, map_sub]
  abel

variable {ξ}

theorem order_response (hξ : ξ ≠ 0) (b : 𝔹) :
    E.response h ξ b (E.order b) =
      h.swing e hi b.1 b.2.1 ⊗ₖ
        (t.unitMat b.2.2 ⊗ₖ (translateMat (t.wire L) (t.wire L)
          (ξ * t.stepCode L (E.ride b)))ᵀ).map (C (σ := Vars L)) := by
  rw [response, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Script.drain, Script.feed,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    order, Tiles.order, mapMat_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← (E.scored b).code _ hξ, mapMat_kronecker,
    Matrix.map_mul, Matrix.map_mul]
  rfl

variable [NeZero (M p)]

/-- The high deformation. -/
def path (E : Exchange t p Y e s hi) (h : Room p s)
    (x : (Format t p Y s).Idx) : Polynomial 𝕡 :=
  let b := x.2.2.1
  let i := front x.2.1 x.1
  let k := rear x.2.2.2
  Polynomial.C (h.swing e hi b.1 b.2.1 k.1 i.1) *
    (Polynomial.C (C (t.unitMat b.2.2 k.2.1 i.2.1)) *
      pascal (Polynomial.X * Polynomial.C (C (t.stepCode L (E.ride b)))) i.2.2.val k.2.2.val)

private theorem eval_pascal (x : Polynomial 𝕡) (j k) (y) :
    (pascal x j k).eval y = pascal (x.eval y) j k :=
  map_pascal (Polynomial.evalRingHom y) x j k

theorem path_order (hξ : ξ ≠ 0) (x) :
    (E.path h x).eval (C ξ) = exportTensor (fun b ↦ E.response h ξ b (E.order b)) x := by
  rw [exportTensor, E.order_response h hξ]
  simp only [path, Polynomial.eval_mul, eval_pascal, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.transpose_apply,
    translateMat_eq_pascal, map_mul, map_pascal]

theorem path_zero (x) :
    (E.path h x).eval 0 = pump e (fun _ ↦ hi) (stock p s Y (t.bundle p) x) := by
  simp only [path, Polynomial.eval_mul, Polynomial.eval_C, eval_pascal, Polynomial.eval_X,
    zero_mul, pascal_zero, front, rear, h.high, stock, Shape.tmul, map_mul,
    Function.comp_apply, pump_C, Bundle.tensor]
  rw [mul_assoc, Bundle.map_tensorOver]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Bundle.tensorOver, Shape.split, Equiv.coe_fn_mk, unitMat, Matrix.single,
    Matrix.of_apply, apply_ite C, map_one, map_zero, ← Fin.ext_iff]
  simp only [ite_mul, one_mul, zero_mul]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  simp only [and_assoc, and_comm, eq_comm]

end Exchange
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
