module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Cargo
import OAI.NumberTheory.Langlands.Prism.LossMixed

/-!
# Sending the bill to individual leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.Finset
open scoped Classical BigOperators

structure Entry where
  amp : ℝ
  rod : ℝ
  /-- Sum of other-leaf amplitudes times pair contacts. -/
  depth : ℝ
  /-- Full rate, including annular charge and slack. -/
  fee : ℝ

variable {I J : Type} [Fintype I] [Fintype J]

namespace Entry

def scalar (x : Entry) (p : Rates) (θ : ℝ) := p.u * p.ρ * (x.amp * x.depth * θ^2)

def budget (x : Entry) (p : Rates) :=
  p.u * p.ρ * (x.amp*x.rod) * (x.fee - p.δ * m2 p.round.f)

/-- Bill comparison, scalar loss computed leafwise vs actual. -/
def Settled (x : I → Entry) (p : Rates) (K : ℕ → ℝ) : Prop :=
  𝔼 k ∈ p.round.steps, ((∑ i, (x i).scalar p (p.round.θ k)) - 2 * K k) ≤
    ∑ i, (x i).budget p

end Entry

namespace Book

variable (b : Book J) (p : Rates) (j : J) (x : I → Entry)

/-- External contribution. -/
def abroad := ∑ k ∈ univ.erase j, b.d j k * b.width k

def depth := b.rod j * b.row j + b.abroad j

structure Posted : Prop where
  width : ∑ i, (x i).amp = b.width j
  nn i : 0 ≤ (x i).amp
  rod i : (x i).rod = b.rod j
  depth i : (x i).depth = b.depth j

  fee i : b.fee j + p.rate + 3 * p.ε ≤ (x i).fee

lemma abroad_eq : b.abroad j + b.d j j * b.width j = ∑ k, b.d j k * b.width k :=
  sum_erase_add _ _ (mem_univ j)

lemma scalar_depth (θ : ℝ) :
    b.inside θ j + b.cross θ j = b.width j * b.depth j * θ^2 := by
  have h : b.intercept θ 0 j = (b.abroad j + b.d j j * b.width j)*θ := by
    rw [abroad_eq,sum_mul]
    exact sum_congr rfl fun k _ => by rw [charge_zero,center,mul_assoc]
  rw [inside,weight,cross,center,h,depth]
  ring

variable {b p j x}

lemma Posted.scalar (h : b.Posted p j x) (θ : ℝ) :
    ∑ i, (x i).scalar p θ = p.u*p.ρ * (b.inside θ j + b.cross θ j) := by
  rw [scalar_depth]
  simp_rw [Entry.scalar,h.depth]
  rw [← mul_sum,← sum_mul,← sum_mul,h.width]

lemma Posted.budget (h : b.Posted p j x) (hp : p.Ok) (hr : 0 ≤ b.rod j) :
    p.u * p.ρ * b.weight j *
      (b.fee j + p.rate + 3*p.ε - p.δ * m2 p.round.f) ≤ ∑ i, (x i).budget p := by
  rw [weight,← h.width,sum_mul,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Entry.budget,h.rod]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h.fee i) le_rfl)
    (mul_nonneg (mul_nonneg hp.unit (zero_le_one.trans hp.rho)) (mul_nonneg (h.nn i) hr))

end Book

abbrev packet (g : I → J) (j : J) := {i // g i = j}

abbrev packets (g : I → J) (j : J) {X : Type*} (f : I → X) : packet g j → X :=
  fun i => f i.val

namespace Entry

variable [DecidableEq J] {p : Rates} {x : I → Entry} {K : ℕ → ℝ}

lemma settle_packets (g : I → J) (k : J → ℕ → ℝ)
    (h : ∀ j, Settled (packets g j x) p (k j))
    (hk : ∀ t ∈ p.round.steps, ∑ j, k j t ≤ K t) : Settled x p K := by
  rw [Settled, ← Fintype.sum_fiberwise g (fun i => (x i).budget p)]
  refine le_trans ?_ (sum_le_sum fun j _ => h j)
  rw [← expect_sum_comm]
  refine expect_le_expect fun t ht => ?_
  rw [sum_sub_distrib, ← mul_sum, ← Fintype.sum_fiberwise g]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (hk t ht) (by norm_num))

lemma settle_posted {b : Book J} (hp : p.Ok) (hr : ∀ j, 0 ≤ b.rod j)
    (g : I → J) (h : ∀ j, b.Posted p j (packets g j x))
    (hk : 𝔼 k ∈ p.round.steps, (b.scalar p (p.round.θ k) - 2*K k) ≤ b.budget p) :
    Settled x p K := by
  rw [Settled, ← Fintype.sum_fiberwise g (fun i => (x i).budget p)]
  refine le_trans ?_ (hk.trans (sum_le_sum fun j _ => (h j).budget hp (hr j)))
  refine expect_le_expect fun k _ => ?_
  rw [← Fintype.sum_fiberwise g, Book.scalar, mul_sum]
  exact sub_le_sub (sum_le_sum fun j _ => ((h j).scalar _).le) le_rfl

end Entry

namespace Entry

def Sound (x : I → Entry) (d : I → I → ℝ) : Prop :=
  ∀ i, (x i).depth = ∑ j, d i j * (x j).amp

lemma Sound.restrict {x : I → Entry} {d : I → I → ℝ}
    [DecidableEq J] (h : Sound x d) (g : I → J)
    (hd : ∀ i k, g i ≠ g k → d i k = 0) (j : J) :
    Sound (packets g j x) (fun i k => d i.val k.val) := by
  rintro ⟨i,hi⟩
  rw [packets,h,← Fintype.sum_fiberwise g,sum_eq_single j]
  · intro a _ ne
    refine sum_eq_zero fun k _ => ?_
    rw [hd,zero_mul]
    exact fun e => ne (k.prop.symm.trans (e.symm.trans hi))
  · simp

lemma Sound.depth {x : I → Entry} {d : I → I → ℝ} (h : Sound x d)
    (b : Book J) (j : J) [DecidableEq J] (g : I → J)
    (hw : ∀ k, ∑ i : packet g k, (x i).amp = b.width k)
    (i : I)
    (int : ∑ t : packet g j, d i t * (x t).amp = b.rod j * b.row j)
    (cross : ∀ k, k ≠ j → ∀ t : packet g k, d i t = b.d j k) :
    (x i).depth = b.depth j := by
  have abroad : b.abroad j = ∑ k ∈ univ.erase j, b.d j k * b.width k := by
    apply add_right_cancel (b := b.d j j * b.width j)
    exact (b.abroad_eq j).trans (sum_erase_add _ _ (mem_univ j)).symm
  rw [Book.depth,abroad,h,← Fintype.sum_fiberwise g,← add_sum_erase _ _ (mem_univ j)]
  exact congrArg₂ (· + ·) int (sum_congr rfl fun k hk => by
    rw [← hw,mul_sum]
    exact sum_congr rfl fun t _ => congrArg (· * _) (cross k (mem_erase.mp hk).1 t))

end Entry

namespace Arena

variable (a : Arena)

/-- Bill settled in this arena, assuming proper slits. -/
def Paid (p : Rates) (x : I → Entry) (s : ℕ → I → a.C) : Prop :=
  (∀ k ∈ p.round.steps, a.D.Proper (s k)) →
    Entry.Settled x p (fun k => a.D.loss (s k))

variable {a} {p : Rates} {x : I → Entry} {s : ℕ → I → a.C} [DecidableEq J]

lemma paid_packets (g : I → J)
    (h : ∀ j, a.Paid p (packets g j x) (fun k => packets g j (s k))) :
    a.Paid p x s := by
  intro hs
  refine Entry.settle_packets g _ (fun j => h j (fun k hk => (hs k hk).restrict g j)) ?_
  intro k hk
  rw [(hs k hk).loss_collect g]
  exact le_add_of_nonneg_left ((hs k hk).collectProper g).loss_nonneg

lemma paid_ship (hp : p.Ok) (g : I → J) {b : Book J} {v : Fleet a J}
    (hv : v.Ready b p) (h : ∀ j, b.Posted p j (packets g j x))
    (hc : ∀ j, ∃ r : Rowboat a (packet g j), v.Cargo b p j r ∧
      ∀ k ∈ p.round.steps, r.slits (p.round.θ k) p.round.f (packets g j (s k))) :
    a.Paid p x s := by
  intro hs
  choose r hr hx using hc
  exact Entry.settle_posted hp hv.rod g h (hv.bound hp hr (fun k hk j => hx j k hk)
    (fun k hk => (hs k hk).restrict g) (fun k hk => (hs k hk).collectProper g)
    (fun k hk => (hs k hk).loss_collect g))

end Arena
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
