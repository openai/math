module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Rod
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Carpet
public import OAI.NumberTheory.RankCircuits.LT.Base.Fixed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Bin

variable (t : Flight K L)

lemma deck_fix (j : ℕ) (x : Bin K s) :
    map s (t.deck j) (map s t.i x) = map s t.i x :=
  ext fun p => by
    rw [at_map, at_map, t.deckB]
    exact Function.IsFixedPt.iterate (t.jobB_i _) j

lemma job_fix (x : Bin K s) : map s t.job (map s t.i x) = map s t.i x := by
  rw [← t.deck_one, deck_fix]

lemma deck_iterate (j : ℕ) (x : Bin L s) :
    map s (t.deck j) x = (map s t.job)^[j] x := by
  induction j with
  | zero => exact ext fun p => by rw [at_map,t.deckB]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ext fun p => by
      rw [at_map, t.deckB, at_map, at_map, t.deckB, Function.iterate_succ_apply']

lemma deck_zero (x : Bin L s) : map s (t.deck 0) x = x := deck_iterate t 0 x

lemma deck_d (x : Bin L s) : map s (t.deck t.d) x = x := by
  rw [t.deck_d, ← t.deck_zero, deck_zero]

lemma deck_add (j k : ℕ) (x : Bin L s) :
    map s (t.deck (j+k)) x = map s (t.deck j) (map s (t.deck k) x) := by
  rw [deck_iterate, deck_iterate, deck_iterate, Function.iterate_add_apply]

private lemma hasTrace (x : Bin L s) :
    ∃ y, map s t.i y = ∑ j ∈ Finset.range t.d, map s (t.deck j) x := by
  choose y hy using fun p => t.trace_exists (atRow p x)
  exact ⟨pack y, ext fun p => by simp [hy, t.deckB]⟩

@[no_expose] def trace : Bin L s →+ Bin K s where
  toFun x := (hasTrace t x).choose
  map_zero' := (map_isometry s t.i).injective (by rw [(hasTrace t _).choose_spec]; simp)
  map_add' x y := (map_isometry s t.i).injective (by
    rw [map_add, (hasTrace t _).choose_spec, (hasTrace t _).choose_spec,
      (hasTrace t _).choose_spec]
    simp [map_add, Finset.sum_add_distrib])

lemma map_trace (x : Bin L s) :
    map s t.i (trace t x) = ∑ j ∈ Finset.range t.d, map s (t.deck j) x :=
  (hasTrace t x).choose_spec

@[fun_prop] lemma continuous_trace : Continuous (trace (s := s) t) := by
  rw [(map_isometry s t.i).isEmbedding.isInducing.continuous_iff]
  simp_rw [Function.comp_def, map_trace]
  fun_prop

lemma ψ_trace (x : Bin L s) : ψ (trace t x) = ψ x := by
  rw [ψ_rows, ψ_rows]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [B.ψ_def, B.ψ_def]
  apply congrArg
  apply t.trace_eq
  rw [← at_map, map_trace, map_sum]
  simp only [at_map, t.deckB]

lemma trace_mul (x : Bin L s) (y : Bin K s) :
    trace t (x * map s t.i y) = trace t x * y := by
  apply (map_isometry s t.i).injective
  simp [map_trace, Finset.sum_mul, deck_fix]

lemma trace_job (x : Bin L s) : trace t (map s t.job x) = trace t x := by
  apply (map_isometry s t.i).injective
  calc
    _ = map s t.job (map s t.i (trace t x)) := by
      rw [map_trace, map_trace, map_sum]
      simp only [deck_iterate, ← Function.iterate_succ_apply,
        ← Function.iterate_succ_apply']
    _ = _ := job_fix t _

lemma ψ_job (x : Bin L s) : ψ (map s t.job x) = ψ x := by
  rw [← ψ_trace t, trace_job, ψ_trace]

end Bin

open Bin

variable {t : Flight K L} {a b : L}

lemma Rod.trace_one (r : Rod t) : trace t (diag s r.e) = 1 := by
  apply (map_isometry s t.i).injective
  simp only [map_trace, map_diag, ← map_sum, r.total, map_one]

lemma Crossed.trace_basis (h : Crossed t a b) {i} (hi : i < t.d) :
    trace t (diag s a * map s (t.deck i) (diag s b)) = if i = 0 then 1 else 0 := by
  apply (map_isometry s t.i).injective
  rw [map_trace, map_diag, ← map_mul]
  simp only [map_diag, ← map_sum, h i hi]
  split <;> simp

lemma Crossed.reconstruct (h : Crossed t a b) (x : Bin L s) :
    ∑ j ∈ Finset.range t.d, map s (t.deck j) (diag s a) *
      map s t.i (trace t (x * map s (t.deck j) (diag s b))) = x := by
  simp_rw [map_trace, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ Finset.range t.d, map s (t.deck i) x *
        map s t.i (trace t (diag s a * map s (t.deck i) (diag s b))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_left_comm, map_mul, ← deck_add, add_comm i j, deck_add]
    _ = ∑ i ∈ Finset.range t.d, if i = 0 then x else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h.trace_basis (Finset.mem_range.mp hi)]
      split
      · subst i; rw [deck_zero, map_one, mul_one]
      · rw [map_zero, mul_zero]
    _ = x := by simp [t.prime.pos]

end Pad

end OAI.NumberTheory.RankCircuits.LT
