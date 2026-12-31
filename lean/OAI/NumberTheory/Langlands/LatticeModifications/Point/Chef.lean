module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew.Sip

/-!
# The bake

A calibrated brew recipe over a palette of primitives. Kettle in vertical units
`u`, brew prices in units `B*u`. One chunk is `W=B/f.w` units horizontal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall

variable {X V I : Type*} [Fintype V] [LinearOrder I] [OrderTop I] [Fintype I]

structure Chef (w : Bean X V I) (f : Flare I) (J : Type*) [LinearOrder J] [Fintype J] where
  k : Kettle w f
  m : Menu f J w.F.r
  B : ℝ
  sugar : 0 < B
  tax : Till.Cash B
  cash : Till.Cash k.u

namespace Chef

variable {w : Bean X V I} {f : Flare I} {J : Type*} [LinearOrder J] [Fintype J]
  (a : Chef w f J)

abbrev u := a.k.u

def W := a.B / f.w
def money := a.B * a.u

def cap := Fintype.card J * (a.m.milk + f.D)
def trim := Fintype.card J * (a.m.milk + 1)

def credit (d : Drink I J) := a.money * a.m.credit d

def dose (x : Brew.Hot I J) := a.B * f.mul x.2

lemma u_pos : 0 < a.u := a.k.money
lemma cash_money : Till.Cash a.money := a.tax.mul a.cash
lemma pos : 0 < a.money := mul_pos a.sugar a.u_pos
lemma W_pos : 0 < a.W := div_pos a.sugar f.slim
lemma rate : a.money / a.u = a.B := mul_div_cancel_right₀ _ a.u_pos.ne'

variable {M : Type*} [AddCommMonoid M] [Module ℝ M]

def mix := a.k.m ()

def blend (L : V → M) := ∑ v, a.mix v • L v
def chunk (L : V → M) := a.W • a.blend L
def list (L : V → M) := (Fintype.card J : ℝ) • a.chunk L

variable {Y : Type*}
def brew (π : Y → X) (gate : Y → ℝ) : Brew Y w f J := ⟨a.k,a.m,π,gate⟩

end Chef
end OAI.NumberTheory.Langlands.LatticeModifications.Point
