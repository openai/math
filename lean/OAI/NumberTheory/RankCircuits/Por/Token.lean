/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Stage
public import OAI.NumberTheory.RankCircuits.Por.Bridge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Real

/-- Coordinates along the two axes at tags 0 and −1. -/
def two (θ : ℝ) (v : Phase) : Phase := (v.1 + cos θ * v.2, -sin θ * v.2)

def back (θ : ℝ) (v : Phase) : Phase :=
  (v.1 + cos θ * (v.2 / sin θ), -(v.2 / sin θ))

lemma two_back {θ} (s : sin θ ≠ 0) (v) : two θ (back θ v) = v := by
  ext <;> simp [two,back]
  field_simp

lemma back_two {θ} (s : sin θ ≠ 0) (v) : back θ (two θ v) = v := by
  ext <;> simp [two,back] <;> field_simp
  ring

def ray (θ : ℝ) (i : ℤ) (x : ℝ) : Phase := (cos (i*θ)*x, sin (i*θ)*x)

lemma lin_ray (θ i x) : lin (ray θ i x) = fun z => x * Assembly.axis θ i z := by
  funext z
  simp [lin,ray,Assembly.axis,Window.rot]
  ring

inductive Token
  | zero
  | tap (i : ℤ) (x : ℝˢ) (l : x ≼ 1)
  | pair (v : Phase)

/-- A tested tag uses home axis (2); pair uses axes 0 and 1. -/
def Token.dir (θ : ℝ) : Token → Phase
  | .zero => 0
  | .tap i x _ => ray θ i (sts x)
  | .pair v => two θ v


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

def Grove.panelMass (r : Grove) := r.ell/r.p.log

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

include S

lemma mat : Size r.panelMass ξ := by
  unfold Grove.panelMass; trop [r.log,S.arc]

def board : Board z.main.G where
  g := gS
  gap := by trop
  m := z.main.G.res (ε^2*r.panelMass)
  size := by rtrop [S.mat,S.e,S.xi]
  K := Token
  dir := Token.dir (r.θ z)
  onto v := ⟨Token.pair (back _ v),two_back S.sin _⟩
  o := Token.zero
  dir_o := rfl

/-- Unit angular shift. -/
def unit (_S : Stage F ξ ε r) (i : ℤ) := ε * hsqrt (r.a * r.p.num^i)

lemma unit_eq (ha : r.Tag ε i a) : S.unit i = ε * hsqrt a.a := by rw [ha.1]; rfl

lemma unit_size (i) : Size (S.unit i) ε := by unfold unit; trop [r.power i,S.zone,S.e]

lemma unit_step (i : ℤ) :
    S.unit (i+1) = hsqrt (std (r.prime.val : ℝ)) * S.unit i := by
  rw [← r.num_eq,unit,unit,zpow_add₀ r.num.1.ne',zpow_one,← mul_assoc,mul_comm _ r.p.num]
  have p := r.num.1
  generalize r.p.num = x, r.a = y at *
  standardize with p
  rw [sqrt_mul p.le]; ring


variable {X Y : z.main.H.Obj}

abbrev strike (D : Deck z r.p X) := F.strike D S.unit

lemma across {D : Deck z r.p X} {E : Deck z r.p Y} {f}
    (l : D.Link E f) (i j x) :
    Across f (S.strike D i j x) (S.strike E i j x) :=
  (l.retag _).swing ..

def act (D : Deck z r.p X) : Token → X.Aut
  | .zero => 1
  | .tap i x _ => S.strike D i 2 x
  | .pair v => S.strike D 0 0 (std v.1) * S.strike D (-1) 1 (std v.2)

lemma across_act {D : Deck z r.p X} {E : Deck z r.p Y} {f}
    (l : D.Link E f) (k) : Across f (S.act D k) (S.act E k) :=
  match k with
  | .zero => .one _
  | .tap .. => S.across l ..
  | .pair _ => Across.mul (S.across l ..) (S.across l ..)
