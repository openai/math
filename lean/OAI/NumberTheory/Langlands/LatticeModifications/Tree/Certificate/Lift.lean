module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Array
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Approx

/-!
# Quantitative range lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} [Abel V] [Measured V] {A D K X Y Z : V} {M : Type}

lemma killed_rank (p : Mor Z Y) (q : Mor Y X) (e : p ≫ₐ q = 0) :
    (len V).rk q ≤ shortfall p := by
  rw [Length.rk_eq_quot_ker]
  exact (len V).quot_anti (Mor.range_le_ker_iff.mpr e)

private lemma pull (b : Mor Y D) (t : Mor X D) :
    ∃ (Z : V) (p : Mor Z Y) (q : Mor Z X),
      shortfall p ≤ (len V).rk (b ≫ₐ t.range.proj) ∧ p ≫ₐ b = q ≫ₐ t := by
  let S := (bip.fst ≫ₐ b - bip.snd ≫ₐ t).ker
  refine ⟨_, S.incl ≫ₐ bip.fst, S.incl ≫ₐ bip.snd, ?_, ?_⟩
  · rw [shortfall, Length.rk_eq_quot_ker]
    apply (len V).quot_anti
    intro y hy
    rw [Mor.mem_ker, Mor.seq_apply, Sb.proj_eq_zero] at hy
    obtain ⟨x,hx⟩ := hy
    have g : bip.pair y x ∈ S := by simp [S, hx]
    obtain ⟨z,hz⟩ := Sb.mem_iff.mp g
    exact ⟨z, by simp [hz]⟩
  · rw [Mor.seq_assoc, Mor.seq_assoc, ← sub_eq_zero, ← Mor.seq_sub]
    exact Mor.le_ker_iff.mp le_rfl

private lemma bound (b : Mor Y D) (t : Mor X K) (k : Mor K D)
    (h : b.range ≤ k.range) :
    (len V).rk (b ≫ₐ (t ≫ₐ k).range.proj) ≤ shortfall t := by
  let u := (t ≫ₐ k).range.proj
  have g : (b ≫ₐ u).range ≤ (k ≫ₐ u).range := by
    rw [Mor.range_seq b u, Mor.range_seq k u]
    exact u.push_mono h
  refine le_trans ((len V).rk_le_of_range_le g) (killed_rank _ _ ?_)
  rw [← Mor.seq_assoc, ← Mor.range_le_ker_iff]
  rw [show u.ker = _ from Sb.ker_proj _]

/-- The row has small generation defect at K. So any vector in
the range of K → D can be lifted, even into a finite row, after
restriction with small cokernel. -/
lemma lift [LengthComplete V] {δ ε : ℝ} (h : δ < ε) {r : M → Mor A K}
    (hd : Defect r δ) {b : Mor Y D} {k : Mor K D} (hb : b.range ≤ k.range) :
    ∃ (Z : V) (p : Mor Z Y) (w : Vec M Z A),
      shortfall p < ε ∧ p ≫ₐ b = dot r w ≫ₐ k := by
  obtain ⟨s,hs⟩ := ((span_quot_limit r).eventually
    (gt_mem_nhds (hd.le.trans_lt h))).exists
  obtain ⟨X,v,g⟩ := capture r s
  obtain ⟨Z,p,q,a,e⟩ := pull b (dot r v ≫ₐ k)
  refine ⟨Z,p,restrict q v, a.trans_lt ?_, ?_⟩
  · exact (bound _ _ _ hb).trans_lt (((len V).quot_anti g).trans_lt hs)
  · rw [e, ← seq_dot, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
