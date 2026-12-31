module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.Ratios
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Halves

/-! # The localized matrix is swap

Distinct factors: uniqueness of fixed pair over a fixed source, and
trace-one normalization. Same factor: cancellation of Euler ratios.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Fix Step Corr

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {x y : Step n E}

lemma wt_inj (h : x.factor ≠ y.factor) {b c : Idxs [y, x]} (e : b.wt = c.wt) :
    b = c := by
  apply Idxs.depth_injective
  funext i
  match i with
  | 0 => simp
  | 1 =>
    funext f j
    by_cases u : y.factor = f
    · have key (a : Idxs [y, x]) : a.wt f j = a.depth 1 f j := by
        erw [Idxs.wt, a.depth_succ 1 (by simp)]
        simp [Step.delta, ← u, h]
      rw [← key, ← key, e]
    · erw [b.depth_succ 0 (by simp), c.depth_succ 0 (by simp)]
      simp [Step.delta, u]
  | i+2 => rw [b.depth_last _ (by simp), c.depth_last _ (by simp), e]

lemma wt_swap (a : Idxs [x, y]) : (Corr.swap2 x y a).wt = a.wt := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (Idxs.join [x] [y]).surjective a
  erw [Corr.swap2_join, Idxs.wt_join, Idxs.wt_join]; exact add_comm ..

lemma total_swap (a : Idxs [x, y]) : total (z ℚ) (Corr.swap2 x y a) = total (z ℚ) a := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (Idxs.join [x] [y]).surjective a
  erw [Corr.swap2_join, total_join, total_join]; exact mul_comm ..

variable [Finite E]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  [CorrMatrix p k n E] [MatrixFormula p k n E]
  [PairProper p k n E]
  (r : Fold p k x y)

lemma distinct (h : x.factor ≠ y.factor) (a : Idxs [x,y]) (b : Idxs [y,x]) :
    loc r.result b a = if b = swap2 x y a then 1 else 0 := by
  obtain ⟨_,_,_,ι,F⟩ := MatrixFormula.exists_formula (p := p) (k := k) (n := n) (E := E)
  have zero j (ne : j ≠ swap2 x y a) : loc r.result j a = 0 :=
    F.support r.degree a j fun e => ne (wt_inj h (e.symm.trans (wt_swap a).symm))
  split
  · subst b
    have t := F.trace_one r.degree a
    rw [r.turn.2.2, map_one, map_one, Fintype.sum_eq_single (swap2 x y a), total_swap,
      mul_div_cancel₀ _ ((map_ne_zero ι).mpr (total_ne_zero (z_injective _) a))] at t
    · exact ι.injective (by rw [map_one, ← t])
    · intro j ne
      rw [zero j ne, map_zero, zero_div]
  · exact zero b ‹_›

omit [PairProper p k n E] in
public lemma awake (hx : x.rank = 1) : Nontrivial (A (chain p k [x])) := by
  obtain ⟨_, _, φ, _⟩ := MatrixFormula.exists_formula (p := p) (k := k) (n := n) (E := E)
  let i : Fin n := ⟨0, x.rank_pos.trans_le x.rank_le⟩
  let a := Idxs.singleton x (Ratio.mark hx i)
  exact (φ.comp (A.pull (fixedChain p k a)).toRingHom).domain_nontrivial

public lemma Fold.loc [Ratio.Ledger p k n E] [ChainOrientationLaws p k n E]
    (hx : x.rank = 1) (a b) :
    Corr.loc r.result b a = if b = swap2 x y a then 1 else 0 := by
  by_cases h : x.factor = y.factor
  · have := awake (p := p) (k := k) hx
    exact Ratio.loc_sum hx r.rank h (r.recipe hx h) a b
  exact distinct r h a b

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
