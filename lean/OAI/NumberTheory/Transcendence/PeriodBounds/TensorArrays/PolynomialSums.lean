module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.CommonScale

/-!
# Statements on sums and polynomial arrays

Used with OperatorBounds ledger, Tablet calculus, finite literal operations.
See Run for conventions. In particular covers sums of gaps, also
needed to estimate differences of output volumes on taking any
further subquotient (claim `difference`).
We give also a polynomial-array hedge on leak for sums of maps,
for arrays obeying total size bounds.

Signatures adapted from proofs Ration, Stash (see there for further credits).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix Filter Topology

variable {ι : Type}

structure Estimates (b : ChargeScale ι) (d : Bulk ι) : Prop where
  entropy (J : Frame ι) (h : b.Polyn (fun i => Fintype.card (J i)))
    (size w : ι → ℝ)
    (hs : ∀ i, 0 ≤ size i) (hsize : Cap b.U (fun i => size i / d i))
    (hw : Cap b.U (fun i => |w i| / b.eps i))
    (p : ∀ i, J i → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hp' : ∀ i, (∑ j, p i j) = 0 ∨ (∑ j, p i j) = 1) :
    Tendsto (fun i => size i * w i * (-∑ j, p i j * Real.log (p i j)) / d i) b.U (𝓝 0)

section

variable (m : ValuedScale ι) (d : Bulk ι) (J : Frame ι) (X : Band J) (p : Pages X)

structure Storage : Prop where
  row :
    Funded m d (allSlots X) (fold p) →
    m.Polyn (fun i => Fintype.card (J i)) →
    (∀ i j, (p i j).Over m.K) →
    Row m d p
  localize : Row m d p → ∀ j : ∀ i, J i,
    Tray m d (.mk fun i => X i (j i)) (fun i => p i (j i))
  subarray : Row m d p → ∀ (I : Frame ι) (f : ∀ i, I i ↪ J i),
    Row (X := fun i => .mk fun j => X i (f i j)) m d (fun i j => p i (f i j))
  sum (Y : Band J) (q : Pages Y) :
    Funded m d (allSlots X) (fold p) →
    Funded m d (allSlots Y) (fold q) →
    Funded m d (allSlots (fun i => (X i).sum (Y i)))
      (fold fun i j => (p i j).sum (q i j))

structure Capacities : Prop where
  storage J X p : Storage m d J X p
  copies (R : Frame ι) (p : ∀ i, Tablet (R i)) (J : Reg ι) {M : ℝ} {l : ℕ}
    (hm : 1 ≤ M) (hj : ∀ i, J.dim i ≤ M * (max 1 (m.step i)⁻¹)^l) :
    Funded m d R p →
    Funded m (d * J.bulk) (allSlots (constant J R)) (fold (copies J p))

end

section

variable [Hot] (C : PriceSystem ι) (d : Bulk ι) (J : Frame ι) (X : Band J)
  (p : Pages X) (t : Row C.mood d p)

structure Account : Prop where
  std_ok : Calm C.toChargeScale p (std p)
  weight (a) (h : Calm C.toChargeScale p a) :
    vol (t.lat C) = trim C.U (fun i => sumWeight C p a i / d i)
  via_merge (Y : Band J) (q : Pages Y) (u : Row C.mood d q) (M)
    (k : ∀ i, InMats C.K (M i)) :
    ∃ r : Row C.mood d (merge p q M), r.lat C = (t.lat C).merge (u.lat C) (block M)
  via_guard (Y : Band J) (q : Pages Y) (u : Row C.mood d q) (M)
    (k : ∀ i, InMats C.K (M i)) :
    ∃ r : Row C.mood d (guardAlong p q M), r.lat C = (t.lat C).guardAlong (u.lat C) (block M)
  loss (Y : Band J) (q : Pages Y) (u : Row C.mood d q) (M)
    (k : ∀ i, InMats C.K (M i)) (a b)
    (ha : Calm C.toChargeScale (merge p q M) a) (hb : Calm C.toChargeScale q b) :
    vol ((t.lat C).merge (u.lat C) (block M)) - vol (u.lat C) = sumLoss C d p q M a b
  gaps (q : Pages X) (u : Row C.mood d q) (a b)
    (ha : Calm C.toChargeScale (join p q) a) (hb : Calm C.toChargeScale q b) :
    gap (t.lat C) (u.lat C) = sumLoss C d p q 1 a b
  difference (q : Pages X) (u : Row C.mood d q) (a b)
    (ha : Calm C.toChargeScale (join p q) a) (hb : Calm C.toChargeScale q b)
    (Y Z : Frame ι) (M h N k) :
    vol (((t.lat C).push Y M h).pull Z N k) - vol (((u.lat C).push Y M h).pull Z N k)
      ≤ sumLoss C d p q 1 a b

structure Books : Prop where
  account J X p t : Account C d J X p t
  light (R : Frame ι) {p} (t : Tray C.mood d R p)
    (a : ∀ i, (p i).clay.Ink) (ha : Cap C.U (fun i => (a i).portLayout.rad / C.eps i)) :
    vol (t.lat C) = trim C.U (fun i => (p i).weight (C.wheel i) (a i) / d i)
  repeat_gap (R : Frame ι) {p q} (t : Tray C.mood d R p) (u : Tray C.mood d R q)
    (J : Reg ι) (hj : C.Polyn (fun i => Fintype.card (J i))) :
    ∃ (x : Row C.mood (d * J.bulk) (copies J p)) (y : Row C.mood (d * J.bulk) (copies J q)),
      gap (x.lat C) (y.lat C) = gap (t.lat C) (u.lat C)

end

structure ArrayLaw : Prop where
  estimates (ι : Type) b d : @Estimates ι b d
  capacities (ι : Type) m d : @Capacities ι m d
  hot : Hot
  books [Hot] (ι : Type) (C : PriceSystem ι) d : Books C d

structure SumLaw : Prop where
  hot : Hot
  sum [Hot] (ι : Type) (C : PriceSystem ι) (h : C.fire = .arch) (d : Bulk ι) (J : Frame ι)
    (R S : Frame ι) {p q} (t : Tray C.mood d R p) (u : Tray C.mood d S q)
    (rp : Row C.mood d (copies J p))
    (rq : Row C.mood d (copies J q))
    (M : Maps (constant J S) (constant J R)) (a b)
    (ha : Calm C.toChargeScale (merge (copies J p) (copies J q) M) a)
    (hb : Calm C.toChargeScale (copies J q) b) :
    vol ((t.lat C).merge (u.lat C) (fun i => ∑ j, M i j)) - vol (u.lat C)
      ≤ sumLoss C d (copies J p) (copies J q) M a b

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Run
