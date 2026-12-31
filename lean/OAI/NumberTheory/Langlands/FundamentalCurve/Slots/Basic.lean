module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.Profile.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Slot systems

Paper 2, fc:ht:bundle.

* `S : Slots R G` a slot bundle for each width and profile, with
  restriction and radix arrows.
* `S.grade w a b` for `a ≤ b`, and induced arrows `S.gres`, `S.grad`.

In the intended application, `S.OK w f` for regular lsc profile `f` if
the width is broad (> mass) or the profile fits a short box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- System of slots in an arithmetic category. -/
structure Slots (R : Arith) (G : Type) [TopologicalSpace G] [MeasurableSpace G] where
  OK : ℝ → Profile G → Prop
  mult : ℝ
  uses : Set Nat.Primes
  slot : ℝ → Profile G → R.Bundle
  /-- For `g ≤ f`. -/
  res (w : ℝ) (f g : Profile G) : Mor (slot w f).obj (slot w g).obj
  /-- For `u ≤ w`. -/
  rad (p : Nat.Primes) (u w : ℝ) (f : Profile G) : Mor (slot u f).obj (slot w f).obj

namespace Slots

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G] (S : Slots R G)

/-- Profile grade `a ≤ b`. -/
@[instance_reducible] def grade (w : ℝ) (a b : Profile G) : R.Bundle :=
  have : IsBundle (S.res w b a).ker.obj := by infer_instance
  Bundle.of (S.res w b a).ker.obj

/-- Inclusion of grade. -/
@[instance_reducible] def inc (w : ℝ) (a b : Profile G) : Mor (S.grade w a b).obj (S.slot w b).obj :=
  (S.res w b a).ker.incl

/-- Induce a map into a grade when possible. -/
def induce (w : ℝ) (a b : Profile G) {X : R.C} (f : Mor X (S.slot w b).obj) :
    Mor X (S.grade w a b).obj :=
  open Classical in if h : ∃ g, g ≫ₐ S.inc w a b = f then h.choose else 0

/-- Restriction of grades when `a' ≤ a`, `b' ≤ b`. -/
def gres (w : ℝ) (a b a' b' : Profile G) :
    Mor (S.grade w a b).obj (S.grade w a' b').obj :=
  S.induce w a' b' (S.inc w a b ≫ₐ S.res w b b')

/-- Radix on grade. -/
def grad (p : Nat.Primes) (u w : ℝ) (a b : Profile G) :
    Mor (S.grade u a b).obj (S.grade w a b).obj :=
  S.induce w a b (S.inc u a b ≫ₐ S.rad p u w b)

/-- Validity of a grade. -/
structure GOK (w : ℝ) (a b : Profile G) : Prop where
  left : S.OK w a
  right : S.OK w b
  le : a ≤ b

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

/-- Basic axioms. -/
structure Valid : Prop where
  mult_pos : 0 < S.mult
  infinite : S.uses.Infinite
  mono {u w f} : S.OK u f → u ≤ w → S.OK w f
  zero (w) : S.OK w 0
  rank {w f} : S.OK w f → (S.slot w f).rank = S.mult * f.mass
  deg {u w f} : S.OK u f → u ≤ w →
    (S.slot w f).deg - (S.slot u f).deg = S.mult * (w - u) * f.moment
  res_self {w f} : S.OK w f → S.res w f f = aid _
  res_trans {w a b c} : S.GOK w a b → S.GOK w b c →
    S.res w c b ≫ₐ S.res w b a = S.res w c a
  res_epic {w a b} : S.GOK w a b → (S.res w b a).Epic
  rad_self {p w f} : p ∈ S.uses → S.OK w f → S.rad p w w f = aid _
  rad_trans {p u v w f} : p ∈ S.uses → S.OK u f → u ≤ v → v ≤ w →
    S.rad p u v f ≫ₐ S.rad p v w f = S.rad p u w f
  rad_comm {p q u v v' w f} : p ∈ S.uses → q ∈ S.uses → S.OK u f →
    u ≤ v → u ≤ v' → v - u = w - v' →
    S.rad p u v f ≫ₐ S.rad q v w f = S.rad q u v' f ≫ₐ S.rad p v' w f
  rad_monic {p u w f} : p ∈ S.uses → S.OK u f → u ≤ w → (S.rad p u w f).Monic
  rad_res {p u w a b} : p ∈ S.uses → S.GOK u a b → u ≤ w →
    S.rad p u w b ≫ₐ S.res w b a = S.res u b a ≫ₐ S.rad p u w a
  square {p q u v v' w f} : p ∈ S.uses → q ∈ S.uses → p ≠ q → S.OK u f →
    u ≤ v → u ≤ v' → v - u = w - v' →
    ShortExactA (bip.lift (S.rad p u v f) (S.rad q u v' f))
      (bip.desc (S.rad q v w f) (- S.rad p v' w f))

end Slots
end OAI.NumberTheory.Langlands.FundamentalCurve
