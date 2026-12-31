module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Column
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Model

/-!
# The slot transform: form completion independently of ambient realization

Apogee: predicate `Lamp` for slot transforms characterized by recipes.
Use Apogee.API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {s : Sample P G} {M : Model s.D} {l : t.Label G} {w : ℝ} {f : Profile G}


section
variable (M)

/-- Wire coefficient functor. -/
@[implicit_reducible]
def coeff (A : M.R.Bundle) : AF R.N M.R.B :=
  M.F.toAF.seq (tRight (A : M.R.B))

/-- Slot structure on a half-line. -/
structure Reed (t : Tape P L) where
  val (v : ℝ) : M.R.Bundle
  rad (p : Nat.Primes) (u v : ℝ) : Mor (val u).obj (val v).obj
  ev (v : ℝ) (n : (t.T v).Neutral) : Mor (M.F.bundle n.inN).obj (val v).obj

/-- Based jet. -/
abbrev Flash (A : M.R.Bundle) := BasedAddMap M.F.toAF (coeff M A)

end

namespace Reed

variable (r : Reed M t)

abbrev column : Column M.R.C := ⟨fun v => (r.val v).obj,r.rad⟩

structure Temper (l : t.Label G) (w : ℝ) (f : Profile G) : Prop where
  col : r.column.Regular t.uses (Set.Ici w)
  eval_rad {u v : ℝ} {p : Nat.Primes} :
    p ∈ t.uses → w ≤ u → u ≤ v → f.mass < u →
    ∀ n n', r.ev u n ≫ₐ r.rad p u v =
      M.R.obj.map (M.F.map (t.radT p u v)) ≫ₐ r.ev v n'
  epi {v : ℝ} : w ≤ v → f.mass < v → ∀ n, (r.ev v n).Epic
  kernel {v : ℝ} : w ≤ v → f.mass < v → ∀ n,
    ∃ q : s.D.sub.sys.pred n.inN, s.D.sub.incl q = l.kernel v f ∧
      ((M.F.bundle n.inN).map _ (r.ev v n)).ker = M.cut q


end Reed

/-- A test. -/
structure Raise (t : Tape P L) (X : R.N) where
  p : Nat.Primes
  v : ℝ
  used : p ∈ t.uses
  n : (t.T v).Neutral
  Z : R.N
  step : Mor Z (X ⊗ₒ n.inN)

namespace Raise

variable {X : R.N} (τ : Raise t X)

/-- Test supported on sections. -/
def On (l : t.Label G) (s : Sample P G) (y : s.D.sub.sys.pred X) : Prop :=
  ((R.ofN τ.Z).map ((R.ofN X).tensor (R.ofN τ.n.inN)) τ.step).range ≤
    (Jet.jetSource l).sections s τ.v (R.ofN X) (s.D.sub.incl y)

/-- The recipe instruction computes a lower bound.

`extractGrade` in proofs.
-/
def out (r : Reed M t) (w : ℝ) :
    ((M.F.bundle X).tensor (r.val w)).Cut :=
  let F := M.F
  let N := τ.n.inN
  ((F.bundle X).gen ◁ₐ (r.val w).map (r.val τ.v) (r.rad τ.p w τ.v)).pull
    (((F.bundle X).gen ◁ₐ (F.bundle N).map (r.val τ.v) (r.ev τ.v τ.n)).push
      (((F.bundle τ.Z).map ((F.bundle X).tensor (F.bundle N))
        (M.R.obj.map (F.map τ.step) ≫ₐ M.R.obj.map (F.mul X N).inv)).range))

end Raise

variable (l w f)

/-- Characterization by recipe lower bounds, attained on a dense set. -/
structure Lens (r : Reed M t) (j : Flash M (r.val w)) : Prop where
  temper : r.Temper l w f
  rank : j.ScalesRank (t.mult * f.mass)
  aff : j.Affine (t.mult * f.moment) ((l.slots.slot w f).deg)
  lower {X : R.N} (y : s.D.sub.sys.pred X) (τ : Raise t X) :
    w ≤ τ.v → f.mass < τ.v → τ.On l s y → τ.out r w ≤ j.cut (M.cut y)
  attained (X : R.N) (a : ℝ) :
    Dense {y : s.D.sub.sys.pred X | ∃ τ : Raise t X,
      a < τ.v ∧ τ.On l s y ∧ τ.out r w = j.cut (M.cut y)}

/-- Predicate on transforms. -/
def Lamp (l : t.Label G) (s : Sample P G) (M : Model s.D) (w : ℝ) (f : Profile G)
    (i : AddMap M.R M.R) : Prop :=
  ∃ (r : Reed M t) (j : Flash M (r.val w)), Lens l w f r j ∧ j.toAddMap = i

variable {l w f} {i : AddMap M.R M.R}

theorem Lamp.rank (h : Lamp l s M w f i) : i.ScalesRank (t.mult * f.mass) := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact h.rank

theorem Lamp.aff (h : Lamp l s M w f i) :
    i.Affine (t.mult * f.moment) ((l.slots.slot w f).deg) := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact h.aff

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
