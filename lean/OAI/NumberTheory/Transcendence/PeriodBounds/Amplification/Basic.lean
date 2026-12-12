module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedCompletion
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LiteralProduct

/-!
# Basic amplification conclusions

*Arithmetic estimates* C2 and auxiliary stabilization of D1.

Whole and the generic Supply library already provide basic math of
the setup. E.g., `Whole.port`: exactly metric completion using
placement of Hall states over finite trays. Here we state results
including:
* approximation on countably many slots (even by good states);
* clipping and approximation;
* stabilization: uncentered fixed states are exactly AuxiliaryCompletion;
* at archimedean places, volume differences on linear subquotients
  of arbitrary output/input dimension ratio.

These results, like the construction principle itself, don't require
polynomial dimension or growth, so apply also in the amplification
with dyadic registers of D1. We let the supply be large enough; for
talking about initial smaller supplies one can simply restrict to
the closure using a specified subset of slots.

Center (hence characterization of *centered* fixed states),
W interpolation, jet constructions and independence etc. are
separate.
-/

/-!
## Tray linear subquotient

For comparing total volumes of outputs, *Arithmetic estimates* C2.
A linear subquotient is encoded as pull to the further-equations solution
subspace then push to the output, as usual.
No dimension restriction on Mid or Out (e.g., may be empty).
In particular Mid need not be given by the equations themselves;
equivalently one gives a basis map onto their solution subspace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice
open scoped Kronecker

variable {ι : Type}

structure SQ (X : Frame ι) where
  Mid : Frame ι
  Out : Frame ι
  incl : Mats X Mid
  proj : Mats Out Mid
  inj : ∀ i, Inj (incl i)
  surj : ∀ i, Surj (proj i)

namespace SQ

variable {X : Frame ι}

def amp (Q : SQ X) (A : Frame ι) : SQ (X.prod A) where
  Mid := Q.Mid.prod A
  Out := Q.Out.prod A
  incl i := Q.incl i ⊗ₖ 1
  proj i := Q.proj i ⊗ₖ 1
  inj i := Inj.kron (Q.inj i) Inj.one
  surj i := (Q.surj i).kron Surj.one

variable [Sound] {W : Env ι} {d : Bulk ι}

def out (Q : SQ X) (x : Lat W d X) : Lat W d Q.Out :=
  (x.pull Q.Mid Q.incl Q.inj).push Q.Out Q.proj Q.surj

def diff (Q : SQ X) (x y : Lat W d X) :=
  vol (Q.out x) - vol (Q.out y)

end SQ

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole

open Supply
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Circuit

section

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
  (C : PriceSystem ι) {S : Mask (Safe C.mood)} (L : Nook C S)
  (I : L.D → Type 1) (A : Safe C.mood)

/-- Amplification conclusions on one register and sufficiently stocked supply. -/
structure Basic : Prop where
  /-- Countably many slots suffice for each point, even to approximate
  by good presentations. Can stay within a specified set of slots if the
  point is already in the subcompletion using those slots. -/
  countable (x : Whole C L I A) (s : Set (Sigma I))
      (withinSupply : s = Set.univ ∨ x ∈ closure {z |
        ∃ t : Tray L.reg I, t.box.Inside s ∧ ∃ a, place C L t a = z}) :
    ∃ u : Set (Sigma I), u.Countable ∧ x ∈ closure {z |
      ∃ t : Tray L.reg I, t.box.Inside (s ∩ u) ∧
        ∃ a : Hall C (A ◇ t.reg), a.val.Good ∧ place C L t a = z}
  /-- To find fresh slots, one can use a larger supply
  (e.g. uncountably many slots of each type). -/
  fresh [∀ d, Uncountable (I d)] (used : Set (Sigma I)) (hc : used.Countable)
      (ha : L.Radius.ok A) : ∃ t : Tray L.reg I, t.box.Inside usedᶜ ∧ t.reg = A

  /-- Given an approximation by a good presentation (in any tray),
  one can clip it, compatibly with placement. For a target already within
  bounds this doesn't harm the accuracy (and so the approximation itself
  moves at most twice the error). -/
  clipped (x : Whole C L I A) {r} (hx : Strip x (o C L I A) r)
      (t : Tray L.reg I) (a : Hall C (A ◇ t.reg)) (ha : a.val.Good) :
    let b := ShiftedLattice.clip a (hallO C (A ◇ t.reg)) r
    b.val.Good ∧ Strip b (hallO C (A ◇ t.reg)) r ∧
    place C L t b = ShiftedLattice.clip (place C L t a) (o C L I A) r ∧
    dist x (place C L t b) ≤ dist x (place C L t a)
  /-- Fixed by all finite permutations of like auxiliary slots
  iff given by a AuxiliaryCompletion state. Moreover, choosing one such AuxiliaryCompletion
  state is of course independent of supply. (See also `move_base`.) -/
  fixed (x : Whole C L I A) :
    (table C L).Fixed x ↔ ∃ y, (table C L).base I y = x
  /-- For such states there's even an invariance allowing different
  tray types via spectator gates fixing the origin. -/
  accuracy {J : L.D → Type 1} (y : AuxiliaryCompletion C S A)
      (s : Tray L.reg I) (t : Tray L.reg J) (g : s.reg ⇝ t.reg)
      (h : run g (hallO C s.reg) = hallO C t.reg)
      (a : Hall C (A ◇ s.reg)) :
    dist ((table C L).base J y) (place C L t (run (idG ⨷ g) a)) =
      dist ((table C L).base I y) (place C L s a)

end

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

section
variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
  (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, Thermal (b.t i))
  {S : Mask (Safe b.arch)} (L : Nook (.arch b s p) S)
  (I : L.D → Type 1) (A : Safe b.arch)

local notation "C" => PriceSystem.arch b s p

/-- Volume differences of outputs in fixed common dimension scale
(here total input dimension). Pull then push by the same matrices
amplified by identity on tray. -/
structure Effect (Q : SQ A.toFrame) (v : Whole C L I A → ℝ) : Prop where
  solo (a b : Hall C A) :
    liftH (v (solo C L I a) - v (solo C L I b)) = Q.diff a.toCell.val b.toCell.val
  placement (t : Tray L.reg I) (a b : Hall C (A ◇ t.reg)) :
    liftH (v (place C L t a) - v (place C L t b)) =
      (Q.amp t.reg.toFrame).diff a.toCell.val b.toCell.val
  bound (x y) : v x - v y ≤ gap x y
  lipschitz : LipschitzWith 1 v
end

def Amplification : Prop :=
  ∃ (_ : OperatorBounds) (_ : Stabilize.{1,1}),
    (∀ {ι : Type} (C : PriceSystem ι) {S : Mask (Safe C.mood)}
      (L : Nook C S) (I : L.D → Type 1) [∀ d, Infinite (I d)] (A : Safe C.mood),
      Basic C L I A) ∧
    (∀ {D : Type 1} (I J : D → Type 1),
      ∃ (K : D → Type 1) (f : Rename I K) (g : Rename J K),
        (∀ d, Uncountable (K d)) ∧ Separate f g) ∧
    (∀ {ι : Type} (W : Env ι) (d : Bulk ι) (X : Frame ι) (Q : SQ X)
      (x y : Lat W d X), Q.diff x y ≤ ShiftedLattice.gap x y) ∧
    (∀ {ι : Type} (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, Thermal (b.t i))
      {S : Mask (Safe b.arch)} (L : Nook (.arch b s p) S) (I : L.D → Type 1)
      [∀ d, Infinite (I d)]
      (A : Safe b.arch) (Q : SQ A.toFrame),
      ∃ v, Effect b s p L I A Q v)

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole
