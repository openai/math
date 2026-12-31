module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Organ

/-!
# Parameters in the orchestra pit
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField ArithmeticGeometry.Langlands.Word RankMotion

namespace Pit

open ArithmeticGeometry.Langlands

set_option autoImplicit false

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K} {R : Rows (AbsGal ℚ) K}

@[expose] public section

def J (c : Codec E K) (H : ℝ) := max 1 (400 * H / log c.base)
def feeCap (c : Codec E K) (R : Rows (AbsGal ℚ) K) (H : ℝ) :=
  √(Fintype.card R.ι * (2 * J c H * bps K) + 1) + 1

def postage (c : Codec E K) :=
  1 + 2 * log (↑(c.carry * c.carryBound 1) : ℝ)

structure Quota (c : Codec E K) (R : Rows (AbsGal ℚ) K) (m : ℕ)
    (H α μ d S : ℝ) : Prop where
  slow : 10000 ≤ S
  density : Fintype.card R.ι ≤ S
  quota : (m:ℝ) ≤ S
  work : J c H ≤ S
  pages : Panel.evalConst ≤ S
  word : bps K ≤ S
  postage_le : postage c ≤ S
  bill_le : bill c m ≤ S
  height : H ≤ S
  disc : d ≤ S
  stage : arc m μ ≤ S
  volume : exp (|α| * arc m μ) ≤ S
  clipA : 4 ^ (m+1) ≤ S
  clipB : 2 ^ (m+1) ≤ S

structure Music (c : Codec E K) (R : Rows (AbsGal ℚ) K) (m : ℕ)
    (H α μ d T q l S : ℝ) : Prop extends Quota c R m H α μ d S where
  big : 1000 * (feeCap c R H)^2 < m
  multi : 1 ≤ (m:ℝ)
  halo : 1 ≤ μ
  high : |α| + 2 ≤ H
  early : S^40 ≤ q
  gap : (100 * ((m:ℝ) + 1)) * log T ≤ q
  late : q ≤ T
  low : 0 ≤ l
  ball : l ≤ T/2 - 100*q

def X (q : ℝ) := exp (q/2)
def Y (T : ℝ) := exp T
def Z (T l : ℝ) := exp (T/2-l)
def W (H T : ℝ) := exp (H*T)
def G (α T : ℝ) := exp (α*T)

def box (c : Codec E K) (H q : ℝ) := ⌈J c H * q⌉₊
def N (q : ℝ) := ⌈(X q)^2⌉₊
def r (q : ℝ) := (2 * log (N q))⁻¹
def U (H T : ℝ) := (W H T)^6
def tol (q : ℝ) := ((X q)^2)⁻¹
def slack (T : ℝ) := (T^2)⁻¹

def rhythm (H T q l : ℝ) : Tempo where
  steps := ⌈(Y T)^2⌉₊
  bins := ⌈(Y T)^2 * (X q)^80 / Z T l⌉₊
  grid := Z T l / (Y T)^2 / (X q)^100
  tail := ((X q)^10)⁻¹
  short := ⌈(Y T)^2 * (X q)^120 / Z T l⌉₊
  size := (W H T)^11
  read := Z T l / (Y T)^2 / (X q)^180
  err := ((X q)^3)⁻¹

end

public lemma ceil {a : ℝ} (ha : 1 ≤ a) : a ≤ ⌈a⌉₊ ∧ (⌈a⌉₊:ℝ) ≤ 2*a :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩

public lemma sqX (q : ℝ) : (X q)^2 = exp q := by
  rw [X,pow_two,← exp_add,add_halves]

public lemma Jone (c : Codec E K) (H : ℝ) : 1 ≤ J c H := le_max_left ..

end Pit
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
