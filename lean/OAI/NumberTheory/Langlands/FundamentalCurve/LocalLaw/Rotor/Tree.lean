module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Row

/-!
# Infinitesimal rotations: tree interface

A law at small scale `h` of an infinite tree of gauges and prices.
U12.3 up to "Finite satisfiability".
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ}

abbrev band : Set ℝ := Icc (1/2) 2

theorem band_pos {p : ℝ} (h : p ∈ band) : 0 < p :=
  lt_of_lt_of_le (by norm_num) h.1

theorem unit_band : 1 ∈ band := ⟨by norm_num, by norm_num⟩

abbrev Slot (G : Type) := band × G

def unit : Slot G := (⟨1,unit_band⟩,1)

def price (x : Slot G) : ℝ := x.1

def dev (x : Slot G) : ℝ := 1 - price x

/-- Priced matrix minus the identity. Used with both exponents
`1+d X` and `-d X`, and with exponent zero for the plain deviation. -/
def A (X : UDual G) (t : ℝ) (x : Slot G) : X.Mat :=
  price x ^ t • X.ρ x.2 - 1

structure Key (S : UDual G → Prop) where
  X : UDual G
  active : S X
  L : X.Mat →L[ℝ] ℝ

abbrev Node (S : UDual G → Prop) := List (Option (Key S))

abbrev Sample (S : UDual G → Prop) := Node S → Slot G

/-- Prescribed deviation for a child given parent data. `none` is a midpoint. -/
def child (d : UDual G → ℝ) (η : Key S → ℝ) : Option (Key S) → Slot G → ℝ
  | none, x => (1/2 : ℝ) * dev x
  | some k, x => η k * k.L (A k.X (1+d k.X) x)

/-- Orthogonality observable. -/
def cross (d : UDual G → ℝ) (X : UDual G) (x y : Slot G) : X.Mat :=
  star (A X (1+d X) x) * A X (-d X) y

structure Law (d : UDual G → ℝ) (η : Key S → ℝ) (h : ℝ) (m : Mean (Sample S)) : Prop where
  root : ∀ x ∈ m.support, |dev (x [])| = h
  step (i k) : ∀ x ∈ m.support, dev (x (k :: i)) = child d η k (x i)
  ortho (X : UDual G) (hv : S X) (i j) :
    m.cen (fun x => cross d X (x i) (x j)) = 0

def Tree (S : UDual G → Prop) (d : UDual G → ℝ) : Prop :=
  ∃ η : Key S → ℝ, (∀ k, 0 < η k) ∧
    ∀ h ∈ Ioo 0 (1/2), ∃ m : Mean (Sample S), Law d η h m

variable (X : UDual G) (t : ℝ)

omit [TopologicalSpace G] in
@[simp] theorem price_unit : price (unit (G := G)) = 1 := rfl

@[simp] theorem A_unit : A X t unit = 0 := by
  simp [A, price, unit]

omit [Group G] [TopologicalSpace G] in
theorem price_band (x : Slot G) : price x ∈ band := x.1.prop


omit [Group G] in
@[fun_prop] theorem price_cont : Continuous (price (G := G)) :=
  continuous_subtype_val.comp continuous_fst

omit [Group G] in
@[fun_prop] theorem dev_cont : Continuous (dev (G := G)) :=
  continuous_const.sub price_cont

@[fun_prop] theorem A_cont : Continuous (A X t) :=
  ((price_cont.rpow_const fun x => Or.inl (band_pos (price_band x)).ne').smul
    (X.urep.continuous_ρ.comp continuous_snd)).sub continuous_const

variable (d)

@[fun_prop] theorem child_cont (η : Key S → ℝ) (k) : Continuous (child d η k) := by
  cases k with
  | none => exact continuous_const.mul dev_cont
  | some k => exact continuous_const.mul (k.L.continuous.comp (A_cont ..))

@[fun_prop] theorem cross_cont {T : Type} [TopologicalSpace T] {x y : T → Slot G}
    (cx : Continuous x) (cy : Continuous y) :
    Continuous (fun i => cross d X (x i) (y i)) :=
  ((A_cont ..).comp cx).star.mul ((A_cont ..).comp cy)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
