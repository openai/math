module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Peeling seams

These interfaces to a version of the seam construction are used by
both P7 (pure saturation) and P8 (surfaces). Cf. P8 §72.4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

/-- One piece of a peel family. We work in primal tapes, of widths
`d ≥ e > 0`. `D` is a clear cut; its quotient will serve to emulate a
triangle. `B` is a cheap auxiliary slot leaving mass `m` in width `e`. -/
structure Seam (S : Seat R K) (d e : ℝ) where
  m : ℝ
  B : Profile K.G
  D : ((S.t.T d).tensor (S.t.T e)).Cut

structure Peeler (S : Seat R K) where
  seam (d e : ℝ) (n : ℕ) : S.Seam d e

namespace Seam

variable {d e : ℝ} (M : S.Seam d e)

/-- The carrier catalyst in width `e`. -/
def N : (S.t.T e).Cut :=
  S.l.kernel e M.B

/-- The multiplier space. When `F` has mass `d − e` it is a mere
carrier catalyst. When `F = 0` it's rather large. -/
def multiplier (F : Profile K.G) : (S.t.T d).Cut :=
  S.l.kernel d (M.B + F)

/-- Transverse to the discarded part of the triangle, generically and
on reduction at all retained primes. -/
structure Transverse (U : ((S.t.T d).tensor (S.t.T e)).Cut) : Prop where
  generic : M.D ⊓ U = ⊥
  sp {p} (hp : p ∈ S.m.retained) (a b : ℝ) :
    let sp := S.P.sp p a b ((S.t.T d).tensor (S.t.T e))
    sp M.D ⊓ sp U = ⊥

/-- Control rectangles exiting the triangle. These will let us
triangularize evaluation to get a rank lower bound on certain products.
We arrange exact mass `m` on the left modulo the prior; on the right,
every sufficiently large list of distinct indices separates. -/
structure Controls where
  left : ℕ → (S.t.T d).Cut
  right : ℕ → (S.t.T e).Cut
  leftExit (I : Finset ℕ) :
    gap (S.l.kernel d M.B) (I.inf left) = min (I.card * M.m) (d - e + M.m)
  rightSeparating : ∃ r : ℕ, ∀ I : Finset ℕ, r ≤ I.card → I.inf right = ⊥
  rectangle i : M.D ≤ (left i).tensor ⊤ ⊔ Sb.tensor ⊤ (right i)

structure Valid : Prop where
  pos : 0 < M.m
  mass : M.B.mass = e - M.m
  regular : K.Regular M.B
  clear : ((S.t.T d).tensor (S.t.T e)).Clear M.D
  big : M.Transverse (Sb.tensor ⊤ M.N)
  small (F : Profile K.G) (hF : F.mass = d - e) :
    M.Transverse ((M.multiplier F).tensor ⊤)
  controls : Nonempty M.Controls

/-- Leakage when both inputs vanish on slots, in units relative to `m`. -/
def leak (F H : Profile K.G) : ℝ :=
  gap
    ((M.multiplier F).tensor (S.l.kernel e H))
    (M.D ⊔ (S.l.kernel d (F + H)).tensor M.N) / M.m

/-- Relative charge of the carrier slot. -/
def charge : ℝ := ((K.energy M.B).toReal + M.B.moment) / M.m

end Seam

namespace Peeler

/-- Ordinary-sense sequence of seams; no ultralimit is necessary.
The leakage vanishes: i.e., the two images, modulo `D`, satisfy an
inclusion up to rank `o(m)`. When `F` is full, both source and target
rank are `(e − H.mass) m` and transverse to `D`, so it is an
identification, and the rule will extend to arbitrary `H`. -/
structure Works (P : S.Peeler) (d e : ℝ) : Prop where
  seam (n : ℕ) : (P.seam d e n).Valid
  small : Tendsto (fun n => (P.seam d e n).m) atTop (𝓝 0)
  charge : Tendsto (fun n => (P.seam d e n).charge) atTop (𝓝 0)
  leak {F H : Profile K.G} (hf : F.mass ≤ d - e) (hh : H.mass < e)
      (hj : H.Jordan) :
    Tendsto (fun n => (P.seam d e n).leak F H) atTop (𝓝 0)

def Valid (P : S.Peeler) : Prop :=
  ∀ ⦃d e : ℝ⦄, 0 < e → e ≤ d → P.Works d e

end Peeler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
