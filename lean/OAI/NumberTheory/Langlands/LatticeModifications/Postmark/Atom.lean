module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.Excess
import OAI.NumberTheory.Langlands.LatticeModifications.Postmark.PostmarkRead

/-! Atom decomposition for the empty marked piece. -/
public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Postmark

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X : Space k} {σ : Equiv.Perm E} {w : List (Step n E)}
  {a : ℕ}


variable [Finite E] [PostmarkAPI p k n E]
    [ChowBM k] [Biv (Space k)] [Orientation k] [CycleAPI k]
    [Good (pt k)] [MarkProper p k n E]
    (z z' : Postmark p k n σ a)

omit [Finite E] [PostmarkAPI p k n E] [Orientation k] in
lemma atom_eval : z.atom.eval (ptClass k) = push z.peg (ptClass k) := by
  unfold atom
  erw [Op.post_eval _ (bounded.proper_in (BProper.id _)) bounded.proper.rep]
  rw [Op.unit_eval]

omit [Finite E] [PostmarkAPI p k n E] [Orientation k] [Good (pt k)] in
private lemma bpr : BProper z.peg :=
  bounded.proper_in (BProper.id _)

variable [FlatBasic k]

open Classical in
lemma weight_atom : z.weight z'.atom = if z = z' then 1 else 0 := by
  have h := PostmarkAPI.open_peg z
  change ptDeg _ ((Op.thenAs _ _ _).eval _) = _
  erw [Op.thenAs_eval _ _ _ z.bpr.rep, atom_eval]
  split
  · subst z'
    have := h.mono
    have s : IsPullback (𝟙 _) (𝟙 _) z.peg z.peg :=
      .of_horiz_isIso_mono ⟨rfl⟩
    rw [Op.eval_push_base _ z.bpr s, flatOp_base h.bsmooth.flat s,
      flatOp_id, Op.unit_eval, push_id, ptDeg_ptClass]
  · rename_i hn
    have s := pb.isPullback z.peg z'.peg
    have := z.bpr.rep.base s |>.source
    have van (x : CH (pb z.peg z'.peg)) : x = 0 := by
      induction x using ch_induction with
      | cl x =>
        exact (hn (((read_eq _ z).mpr ⟨_, s.pt_comm x⟩).symm.trans
          ((read_eq _ z').mpr ⟨_,rfl⟩))).elim
      | _ => simp_all
    rw [Op.eval_push_base _ z'.bpr s, van (Op.eval _ _), map_zero, map_zero]

variable [ChowPointAPI k]

omit [Orientation k] [FlatBasic k] in
lemma induction {P : Op (pegs p k n σ a).toPt → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ c : ℚ, ∀ x, P x → P (c • x))
    (atom : ∀ z : Postmark p k n σ a, P z.atom)
    (x) : P x := by
  rw [← ofCH_eval_pt x]
  generalize x.eval _ = u
  induction u using ch_induction with
  | zero => rwa [map_zero]
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | smul => rw [map_smul]; exact scale _ _ ‹_›
  | cl t =>
    obtain ⟨z,hz⟩ := PostmarkAPI.cover _ _ t
    obtain ⟨g,hg⟩ := (PostmarkAPI.open_peg z).exists_lift (locus.incl (closure {t})) (by
      have h := CycleAPI.closedMap z.bpr
      exact (range_ptMap_onSet _).subset.trans
        (closure_minimal (Set.singleton_subset_iff.mpr hz) h.isClosed_range))
    have hf : BProper g := BProper.of_comp (hg.symm ▸ locus.proper isClosed_closure) z.bpr.rep
    let m := push g (ChowBM.germ t)
    convert scale (ptDeg k m) _ (atom z) using 1
    apply (pt_duality k).ext
    have h := (Op.onClass (ptClass k) _).map_smul (ptDeg k m) z.atom
    change (ptDeg k m • z.atom).eval (ptClass k) = ptDeg k m • z.atom.eval (ptClass k) at h
    rw [h]
    rw [ofCH_eval, atom_eval, ← map_smul, ptDeg_spec]
    unfold cl m
    rw [← hg,push_comp hf z.bpr]

lemma sum_atom [Fintype (Postmark p k n σ a)] (x : Op (pegs p k n σ a).toPt) :
    (∑ z : Postmark p k n σ a, z.weight x • z.atom) = x := by
  classical
  induction x using Postmark.induction with
  | zero => simp
  | add => simp_all [add_smul, Finset.sum_add_distrib]
  | scale => simp_all only [map_smul, smul_assoc, ← Finset.smul_sum]
  | atom => simp [weight_atom]

end OAI.NumberTheory.Langlands.LatticeModifications.Postmark
