module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Grid
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Tile
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec

/-!
# Fixed data of the lift

Carrier coordinates for the layout are all monomials up to the
seed degree, transported by symmetric powers of affine-linear
transformations. In particular we have an excitation: the shift
by the seed x, taking the zero-evaluation vector to an active vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix

set_option synthInstance.maxSize 1024

structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  /-- Power register degree bound. -/
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000

namespace Config

variable (P : Config)

lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2

def pages : ℕ := P.B.n ^ Fintype.card P.B.W

instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩

abbrev V := Mon P.s.ι P.s.d
abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
abbrev T := P.Key × P.V
abbrev Pad := P.B.M → ZMod P.B.n

abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages

abbrev Zn := ZMod P.B.n
abbrev H := P.deck.H
abbrev Spine (m : ℕ) := P.H × Fin m
abbrev Aux := P.L.book.Lower × P.L.XY
abbrev State (m : ℕ) := P.L.State (P.Spine m)
abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
abbrev Model := P.L.Model P.B.Label
abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m

def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponent weight of a state. -/
def wt {m} (t : P.State m) := P.L.book.weight t.1.1

def wtMax := Fintype.card P.L.Cell * P.pages

lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _

def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
def rate := (P.A : ℝ)⁻¹

lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity

lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity

/-- Truncation for the low part of Y. -/
def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊

section Carrier

abbrev Gal := GK P.s.F

def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)

lemma C_val : P.C.val = affMat P.s.d P.s.V.P.val 0 := rfl

def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))

lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl

def e : P.V → ℤ := evalVec P.s.d 0
def w : P.V → ℤ := evalVec P.s.d P.s.x

lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _

lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]

/-- Sign choice; false is forward. -/
def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x

@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl

def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩

def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)

lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]

lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]

def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)

lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl

def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)

lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, _root_.map_mul]
  rfl

lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, _root_.map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl

def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..

def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper

def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F

variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)

lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..

lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]

lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = castZ[P.Zn] (P.move b).val * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl

lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, _root_.map_mul, map_inv, AGL.map_sym]

end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
