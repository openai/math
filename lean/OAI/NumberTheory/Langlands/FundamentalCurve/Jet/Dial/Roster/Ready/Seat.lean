module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Echo

/-!
# Phase splitting of the crossed image
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G]
variable {p : Nat.Primes} {w a b : ℝ} {j : ℤ}
variable (hp : p ∈ r.motion.retained) (cr : Cross p j B C a b)
include hp cr

local notation "k" => r.cross B C w p a b

private lemma cross_echo (e : P.Eval p) {s : Set G} (hs : MeasurableSet s)
    {t} (ht : t = (· * r.motion.h p e ^ j) ⁻¹' s) :
    e.gap ((k).push (r.column B w p a b t))
      (r.column C w p a b s) ≤ 0 := by
  subst t
  rw [h.column_eq hp (hs.preimage (continuous_mul_const _).measurable),
    h.column_eq hp hs, (r.cross_has B C w p a b).push]
  apply Mix.echo e _ ((P.place p).isLocal_reduce ..)
    (fun _ => (P.place p).isLocal_reduce ..)
  intro i
  rw [e.gap_eq ((P.place p).isLocal_reduce ..)]
  exact sub_nonpos.mpr (((h.phase i).localAt hp).cross _ e cr hs).le

lemma seat {U : (r.S B w).Cut} (u : r.Splits B w U) :
    r.Seated C w p a b ((k).push (P.sp p a b (r.S B w) U)) := by
  intro s hs
  refine Dial.echo (f := (k).push) ((P.place p).isLocal_reduce ..) (k).push_mono (k).push_sup ?_
  intro e
  let t := (· * r.motion.h p e ^ j) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (continuous_mul_const _).measurable
  exact ⟨_,_, h.spec_seat hp cr.le u ht,
    h.cross_echo hp cr e hs rfl, h.cross_echo hp cr e hs.compl rfl⟩

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
