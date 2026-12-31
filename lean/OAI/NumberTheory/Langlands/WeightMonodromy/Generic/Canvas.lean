module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Bridge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Tariff

/-!
# Canvases

Depth and arithmetic calibration for the bridge. The interface for ruling
out arithmetic polarity failure will be that there is no rush of canvases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands


open Tile Real _root_.NumberField Word

variable (F E K : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

structure Stock where
  R : Rows (AbsGal F) K
  k : ℕ
  c : Codec E K
  P : FinPlace F → Prop
  C : ℝ

def wick {F : Type} [Field F] (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (k n : ℕ) :
    AbsGal F →* Word K n where
  toFun g := red n (light K k g)
  map_one' := by rw [map_one,red_one]
  map_mul' g h := by rw [map_mul, red_mul (norm_light ..).le (norm_light ..).le]

variable {F E K}

structure Stem (p : Pace) (n : ℕ) (C : ℝ) where
  x : ℕ
  y : ℕ
  xy : x ≤ y
  yn : y ≤ n
  cost : (y : ℝ) - x ≤ C*p.t

theorem Stem.xn {p n C} (l : Stem p n C) : l.x ≤ n := l.xy.trans l.yn

def Brief (c : Codec E K) (x y : ℕ) {n} (z : Word K n) : Prop :=
  ∃ t : 𝓞 E, z = c.red n t ∧ house (t:E)*c.base^x ≤ c.base^y

variable (s : Stock F E K) {p : Pace} {n : ℕ}

def Stock.fairStem (R : Rows (AbsGal F) K) (l : Stem p n s.C) : Prop :=
  ∀ g h, Ping s.R s.k p n g h →
    Brief s.c l.x l.y (redVec n (R.row h) ⬝ᵥ redVec n (R.col g))

def Stock.shift (n : ℕ) (g h : AbsGal F) :=
  wick K s.k n (g*h⁻¹) • redVec n (s.R.col g)

def Stock.bill (num cyc : Stem p n s.C) (g h : AbsGal F) :=
  (word s.c cyc.yn).gain (word s.c num.yn) (redVec n (s.R.row h) ⬝ᵥ s.shift n g h)

structure Canvas where
  p : Pace
  n : ℕ
  showers : Showers s.R s.k s.P p n
  cost : (n : ℝ) ≤ s.C*p.T
  num : Stem p n s.C
  cyc : Stem p n s.C
  le : cyc.y ≤ num.y
  okNum : s.fairStem s.R num
  okCyc : s.fairStem (lamp F K s.k) cyc
  cheap {g h} : Prize s.R s.k s.P p n g h →
    s.bill num cyc g h ≤ s.C
  dear {g h} : Prize s.R s.k (fun v => ¬ s.P v) p n g h →
    p.T - s.C ≤ s.bill num cyc g h

structure Lab where
  can : ℕ → Canvas s
  rush : Rush (fun j => (can j).p)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
