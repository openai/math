module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Packages
public import OAI.NumberTheory.Langlands.Mor.TorsionGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Rig
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pair
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Packing at a prime
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Packing

variable {R : Arith}
variable {X Y Z : R.C} [IsTorsion X] [IsTorsion Y] [IsTorsion Z]
variable {X' Y' Z' : R.C} [IsTorsion X'] [IsTorsion Y'] [IsTorsion Z']
variable {f : Mor X Y} {g : Mor X Z} {f' : Mor X' Y'} {g' : Mor X' Z'}

lemma torsion (k : f.ker ⊓ g.ker = ⊥) : Packing f g :=
  of_ker f.gapT g.gapT k rk_sb_bot rk_sb_bot rk_sb_bot

lemma range (p : Packing f g) (p' : Packing f' g')
    (tot : R.deg X = R.deg Y + R.deg Z)
    {a : Mor X X'} {b : Mor Y Y'} {c : Mor Z Z'}
    (l : a ≫ₐ f' = f ≫ₐ b) (r : a ≫ₐ g' = g ≫ₐ c) :
    Packed f' g' a.range b.range c.range := by
  have l' : f'.push a.range ≤ b.range := by
    rw [← Mor.range_seq, l, Mor.range_seq]
    exact Mor.push_le_range ..
  have r' : g'.push a.range ≤ c.range := by
    rw [← Mor.range_seq, r, Mor.range_seq]
    exact Mor.push_le_range ..
  refine ⟨l', r', le_antisymm (p' l' r') ?_⟩
  rw [rk_sb, rk_sb, rk_sb]
  have k : rk a.ker ≤ rk b.ker + rk c.ker := by
    apply p <;> rw [Mor.push_le_iff, ← Mor.ker_seq]
    · rw [← l, Mor.ker_seq]
      exact Mor.ker_le_pull ..
    · rw [← r, Mor.ker_seq]
      exact Mor.ker_le_pull ..
  rw [rk_sb, rk_sb, rk_sb] at k
  rw [R.deg_exact a.short_factor, R.deg_exact b.short_factor, R.deg_exact c.short_factor] at tot
  linarith only [tot, k]

end Packing

private lemma tapeKer {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    (h : t.Valid) {B C D : Box L} (g : Fuse.Pair B C D)
    {p} (hp : p ∈ t.uses) (w a b) :
    (t.resR p B C w a b).ker ⊓ (t.resR p B D w a b).ker = ⊥ := by
  classical
  have l := FBand.Partition.singleton C.band
  rw [g.seam] at l
  have k := l.union (FBand.Partition.singleton D.band)
  rw [g.lo, g.hi, Finset.singleton_union] at k
  have q := h.resR_subdivide hp k w a b
  have c : B.withBand C.band = C := Box.ext rfl g.left_age.symm
  have d : B.withBand D.band = D := Box.ext rfl g.right_age.symm
  rwa [Finset.inf_insert, Finset.inf_singleton, c, d] at q

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable {D : Box L} {p : Nat.Primes}

lemma red_packing (g : Fuse.Pair B C D) (hp : p ∈ r.motion.retained) (w a b) :
    Packing ((P.reduce p a b).map (r.res B C w)) ((P.reduce p a b).map (r.res B D w)) := by
  apply Packing.torsion
  rw [((r.mixer B w).red_has _ (r.res_has B C w) (P.place p) a b).ker,
    ((r.mixer B w).red_has _ (r.res_has B D w) (P.place p) a b).ker,
    ← Mix.inf, ← (r.red B w p a b).bot]
  exact congrArg _ (funext fun i => tapeKer (h.phase i).tape g ((h.phase i).subset hp) _ _ _)

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
