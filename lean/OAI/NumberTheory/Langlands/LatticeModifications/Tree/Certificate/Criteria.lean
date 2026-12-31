module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Approx
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Generation
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Lift

/-!
# Kernel and universal-property criteria
-/

section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {A B C Y : V} {M : Type}
  {r : M → Mor A B} {u : M → Mor A C} {s : Stencil A M} {v : Vec M Y A}

private lemma killed (h : s.Respects r) (h' : Basic s v) : dot r v = 0 := by
  obtain ⟨l,w,a,rfl⟩ := h'
  obtain ⟨q,e⟩ := h l
  have eq : (fun i => r ((s.line l).index i)) = _ := funext e
  rw [dot_fold, eq, ← dot_seq, a, Mor.zero_seq]

variable [Abel V] [Measured V]

private lemma approx_killed
    (h : ∀ ⦃X⦄ (w : Vec M X A), Basic s w → dot r w = 0)
    (hv : Approx s v) :
    dot r v = 0 := by
  by_contra ne
  have hp : 0 < (len V).rk (dot r v) :=
    ((len V).rk_nonneg _).lt_of_ne (Ne.symm ((len_faithful V).rk_eq_zero.not.mpr ne))
  obtain ⟨X,p,b,ι,_,w,c,e⟩ := hv _ hp
  refine (killed_rank p (dot r v) ?_).not_gt b
  rw [seq_dot, e, map_sum]
  exact Finset.sum_eq_zero fun i _ => h _ (c i)

variable [LengthComplete V]

/-- Graph descent from just finite kernels. -/
private lemma factors (g : Generates r)
    (h : ∀ ⦃X⦄ (w : Vec M X A), dot r w = 0 → dot u w = 0) :
    Factors r u := by
  let graph m := bip.lift (r m) (u m)
  apply g.factors
  apply le_of_tendsto (span_limit graph)
  refine Filter.Eventually.of_forall fun d => ?_
  obtain ⟨X,w,c⟩ := capture graph d
  refine le_trans ((len V).sb_mono c) ?_
  change (len V).rk (dot graph w) ≤ _
  refine le_trans ((len V).rk_le_of_ker_le (g := dot r w) ?_) ((len V).rk_le_tgt _)
  rw [Mor.le_ker_iff, seq_dot]
  let k := (dot r w).ker.incl
  have a : dot r (restrict k w) = 0 := by
    rw [← seq_dot]
    exact Mor.le_ker_iff.mp le_rfl
  change dot graph (restrict k w) = 0
  apply bip.ext_in
  · simpa only [dot_seq, graph, bip.lift_fst, Mor.zero_seq] using a
  · simpa only [dot_seq, graph, bip.lift_snd, Mor.zero_seq] using h _ a

public theorem exact_of_solved (t : s.Universal r) (h : Solved s r) : Exact s r where
  generates := t.generates
  kernel_iff v := by
    have g : s.Respects r := (t.factors _).mp ⟨aid _, fun _ => (Mor.seq_aid _).symm⟩
    exact ⟨h _, approx_killed fun _ _ => killed g⟩
  factors_iff u :=
    ⟨fun f _ _ => killed ((t.factors _).mp f),
      fun g => factors t.generates (fun _ _ e => approx_killed (@g) (h _ e))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
