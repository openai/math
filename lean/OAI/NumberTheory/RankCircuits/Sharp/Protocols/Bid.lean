module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Swap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {I V : Type} [Fintype I]

/-- Funding plan. u and w are entropy and height units. Rate q is the
effective bid for growth of the sum; D is a coarser bound in case
of uncertainty in initial entropy (error E). L, a spread charge,
allows both postage and sensor reserve flexibility. C is the above-cost
initial credit needed. -/
structure Bid (g : Rig P A I V) (u w q D L E C : ℝ) where
  M : ℝ
  v : I → ℝ
  θ : ℝ
  p : I → ℝ
  r : I → ℝ
  units : 0 < u ∧ 0 < w ∧ 0 ≤ D ∧ 0 ≤ L
  postage : w * g.postage = u * θ
  spread : θ ≤ L
  prices (i) : p i ≤ D
  mail : u * g.y.H g.mail ≤ M
  sensors (i : I) {γ : Type} {z : Desk P γ} {f : γ → g.β} :
    g.Standby z f → u * z.H (g.sensor i ∘ f) ≤ v i
  entropy : M + ∑ i, v i ≤ u * g.y.e + E
  liquid : w * g.y.liquid g.ticket ≤ θ * M + ∑ i, (r i + p i * v i) + C
  free : q = D ∨
    let t := g.test D (fun i => D - p i)
    q ≤ D ∧ Encoder.Free g.y t g.Y (D-q) ∧
    u * cold g.y t ≤ D * M + ∑ i, (D - p i) * v i

namespace Bid
variable {g : Rig P A I V} {u w q D L E C : ℝ} (b : Bid g u w q D L E C)


/-- Credit above reserve released in a sensor input exposure. -/
def credit (i : I) {f : γ → g.β} (t : Shot P (g.sensor i ∘ f)) :=
  w * t.r - b.p i * (u * t.e) - b.r i + L * (b.v i - u * t.e)

def Settled :=
  ∀ (i : I) {γ : Type} (f : γ → g.β) (t : Shot P (g.sensor i ∘ f)),
    g.Standby t.pre f → 0 ≤ b.credit i t

variable [Laws P] [AddCommGroup A] {x : Desk P α} {X : α → A}
         (s : Swap x X g)

def mailLoss := b.M - u * s.note.income
def loss (i) := b.v i - u * (s.shot i).e

theorem mm : 0 ≤ b.mailLoss s :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_left s.mail_cap b.units.1.le).trans b.mail)

theorem nn (i) : 0 ≤ b.loss s i :=
  sub_nonneg.mpr (b.sensors i (s.standby i))

variable {Δ : ℝ} (h : u * combine x X g.y g.Y = u * x.e + Δ)
include h

theorem total : b.mailLoss s + ∑ i, b.loss s i ≤ Δ + E := by
  unfold mailLoss loss
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  cash only [h,b.entropy,congrArg (u * ·) s.total]

theorem cap (i) : b.loss s i ≤ Δ + E :=
  (Finset.single_le_sum (f := b.loss s) (fun j _ => b.nn s j) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_left (b.mm s)).trans (b.total s h))


theorem recovered :
    (D-q) * Δ ≤ D * b.mailLoss s + ∑ i, (D-b.p i) * b.loss s i := by
  have d : 0 ≤ D := b.units.2.2.1
  have cheap (i) := sub_nonneg.mpr (b.prices i)
  rcases b.free with e | ⟨le,free,price⟩
  · rw [show D-q = 0 from sub_eq_zero.mpr e.symm,zero_mul]
    exact add_nonneg (mul_nonneg d (b.mm s))
      (Finset.sum_nonneg fun i _ => mul_nonneg (cheap i) (b.nn s i))
  have paid := mul_le_mul_of_nonneg_left (s.warm (sub_nonneg.mpr le) d cheap free) b.units.1.le
  have eq (i) : (D-b.p i) * b.loss s i =
      (D-b.p i)*b.v i - u*((D-b.p i)*(s.shot i).e) := by
    unfold loss; ring
  unfold mailLoss
  simp_rw [eq,Finset.sum_sub_distrib,←Finset.mul_sum]
  cash only [price,paid,congrArg ((D-q) * ·) h]

theorem recovery :
    ∑ i, b.p i * b.loss s i ≤ q * Δ + D * E := by
  have r := b.recovered s h
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at r
  cash only [r,mul_le_mul_of_nonneg_left (b.total s h) b.units.2.2.1]


theorem payout :
    w * s.sum.r + ∑ i, b.credit i (s.shot i) ≤
      w * x.ht + C + q * Δ + D * E + L * (Δ + E) := by
  have eq (i) : b.credit i (s.shot i) =
      w * (s.shot i).r - (b.r i + b.p i * b.v i)
        + b.p i * b.loss s i + L * b.loss s i := by
    unfold credit loss; ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum]
  have sr : b.θ * b.mailLoss s + L * ∑ i, b.loss s i ≤ L * (Δ+E) := by
    cash only [mul_le_mul_of_nonneg_right b.spread (b.mm s),
      mul_le_mul_of_nonneg_left (b.total s h) b.units.2.2.2]
  unfold mailLoss at sr
  cash only [sr,b.recovery s h,b.liquid,
    mul_le_mul_of_nonneg_left s.expense b.units.2.1.le,
    congrArg (· * s.note.income) b.postage]

theorem payout_settled (ok : b.Settled) :
    w * s.sum.r ≤ w * x.ht + C + q * Δ + D * E + L * (Δ + E) :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    ok i _ (s.shot i) (s.standby i))).trans (b.payout s h)

end Bid

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
