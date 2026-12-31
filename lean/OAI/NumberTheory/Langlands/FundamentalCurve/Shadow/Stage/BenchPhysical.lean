module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Benches given by physical readings at models
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {M : Type} {d : M → Model k P} {X : Type}

/-- Rank-height tests given by scores. Use a single faithful test for a
unary stage (or all tests on a stage over several poses). -/
structure Lab (B : Stage d) (b : X → M) (s : ∀ x, Scores A (d (b x)).R) : Prop where
  play (x) : (s x).Play (d (b x))
  faithful (a : B.Chart) : (∀ x, B.read (b x) a = 0) → a = 0
  rat (x a) : (s x).rat (B.read (b x) a)

/-- Physical readings of a mask. -/
structure Light (B : Stage d) (b : X → M) (s : ∀ x, Scores A (d (b x)).R)
    (m : Mask B.Chart) (i : P.I) : Prop where
  mem (S) : m S ∈ B.word {i}
  clear (x S) : (s x).Clear (B.read (b x) (m S))
  rank (x S) : (s x).rank (B.read (b x) (m S)) ≤ mass S

namespace Lab

variable {B : Stage d} {b : X → M} {s : ∀ x, Scores A (d (b x)).R} (h : B.Lab b s)

/-- Bench given by physical tests. -/
def bench (h : B.Lab b s) : B.Bench X := by
  letI := h.play
  exact {
    rank x a := (s x).rank (B.read (b x) a)
    height x a := (s x).height (B.read (b x) a)
    rank_zero x := by rw [map_zero, (s x).rank_zero]
    rank_neg x a := by rw [map_neg, (s x).rank_neg]
    rank_add x a c := by rw [map_add]; exact (s x).rank_add ..
    rank_mul x a c := by rw [map_mul]; exact (s x).mul.rank_left ..
    sep a ha := h.faithful a (fun x => (s x).rank_eq_zero.mp
      ((ha x).antisymm ((s x).rank_nonneg _)))
    height_zero x := by rw [map_zero, (s x).height_zero]
    height_one x := by rw [map_one, (s x).height_one]
    nonneg x a := (s x).height_nonneg (h.rat x a)
    add x a c := by rw [map_add]; exact (s x).height_add (h.rat x a) (h.rat x c)
    mul x a c := by rw [map_mul]; exact (s x).mul.height (h.rat x a) (h.rat x c) }

theorem feather (slice : ∀ x, (d (b x)).SliceBound (s x))
    {m : Mask B.Chart} {i : P.I} (hm : B.Light b s m i) :
    h.bench.Feather m i := by
  refine ⟨hm.mem, hm.rank, fun {I} hi a ha x S => ?_⟩
  let := h.play
  change (s x).height (B.read _ _) ≤ _
  rw [map_mul]
  have dj : Disjoint ({i} : Finset P.I) I := by simpa using hi
  exact (slice x dj (Obs.supp (hm.mem S) _) (Obs.supp ha _)
    ((m.idempotent S).map (B.read (b x))) (hm.clear x S) (h.rat x a)).trans
    (mul_le_mul_of_nonneg_right (hm.rank x S) (h.bench.nonneg x a))

end Lab
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
