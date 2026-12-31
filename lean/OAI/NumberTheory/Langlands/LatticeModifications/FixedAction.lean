module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose

/-!
Correspondence composition on fixed bounded pieces as well.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.bounded
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    [ChowBM k] [Biv (Space k)] [Good (pt k)] [ProperCancel (Space k)]
    [PairProper p k n E] [MarkProper p k n E]
    {u v w : List (Step n E)} {S T : Space k} {a : ℕ}

local notation "B" w:max => bounded p k σ w a
local notation "P" w:max => path p k σ w a
local notation "A" u:max v:max => after p k σ u v a

private lemma eval_act (α : Corr p k u v) (x : Op (B u).toPt) (c : CH (pt k)) :
    (act α x).eval c =
    BM.push (A u v) (α.act (pb.isPullback _ _) (x.eval c)) := by
  have h := (PairProper.proper u v).base (pb.isPullback _ (P u))
  erw [act, LinearMap.flip_apply, Op.bind_apply,
    Op.post_eval _ (proper_in (proper_toPt h proper)) proper.rep,
    Op.thenAs_eval _ _ _ h.rep, Op.base_eval]

omit [Good (pt k)] in
private lemma proper_after : BProper (A u v) :=
  proper_in (proper_toPt ((PairProper.proper u v).base (pb.isPullback _ _)) proper)

private lemma eval_post {f : S ⟶ chain p k u} (hf : BProper f) (α : Op f)
    (j : S ⟶ pair p k u v) (e : j ≫ pair.fst .. = f)
    {z : T ⟶ S} {q : T ⟶ B u} (t : IsPullback z q f (P u))
    (s : T ⟶ B v) (es : z ≫ j ≫ pair.snd .. = s ≫ P v)
    (x : Op (B u).toPt) (c : CH (pt k)) :
    (act (α.post j e) x).eval c = BM.push s (α.act t (x.eval c)) := by
  have hj := proper_via hf (PairProper.proper ..) e
  subst f
  have b := pb.isPullback (pair.fst p k u v) (P u)
  obtain ⟨d,g,h⟩ := split_pb t b
  have := hf.rep t
  have := (PairProper.proper ..).rep b
  have eq : d ≫ A u v = s := by
    apply hom_ext
    apply marked.ext
    change (d ≫ pb.fst ..) ≫ pair.snd .. = s ≫ P v
    rw [← g.w, Category.assoc, es]
  rw [eval_act, α.post_act hj (PairProper.proper ..).rep b g h t,
    ← BMLaws.push_comp (hj.base g) proper_after, eq]

variable [ChowPointAPI k]

lemma act_id (x : Op (B u).toPt) : act (Corr.id p k u) x = x := by
  apply (pt_duality k).ext
  erw [Corr.id, Corr.graph,
    eval_post (.id _) _ _ _ (.id_vert (P u)) (𝟙 _) rfl,
    Op.unit_act, BMLaws.push_id]

set_option backward.isDefEq.respectTransparency.types false in
lemma act_then (α : Corr p k u v) (β : Corr p k v w) (x : Op (B u).toPt) :
    act (Corr.thenCorr α β) x = act β (act α x) := by
  apply (pt_duality k).ext
  -- Evaluate both compositions against point degree, through the
  -- common support: bounded marked chain in u, and two further chains
  -- in v and w, matching endpoints.
  have t := pb.isPullback (pair.fst p k u v) (P u)
  have s := pb.isPullback (pair.fst p k v w) (P v)
  have g := pb.isPullback (pair.fst p k v w) (pair.snd p k u v)
  obtain ⟨D,z,m,h⟩ := obtain_pb (pb.snd (pair.fst p k v w) (pair.snd p k u v))
    (pb.fst (pair.fst p k u v) (P u))
  have r := h.paste_horiz g
  have e : A u v ≫ P v = pb.fst .. ≫ pair.snd .. := rfl
  obtain ⟨d,b,f⟩ := map_pb r s e
  have t_p := PairProper.proper (p := p) (k := k) u v
  have s_p := PairProper.proper (p := p) (k := k) v w
  have := t_p.rep t
  have := s_p.rep s
  have := s_p.rep r
  conv_rhs =>
    rw [eval_act, eval_act, β.natural r s proper_after e f b.w,
      ← BMLaws.push_comp (proper_after.base b.flip) proper_after]
  rw [Corr.thenCorr, Op.bind_apply,
    eval_post ((s_p.base g).comp t_p) _ _ _ (h.paste_vert t) (d ≫ A v w)
      (congrArg (· ≫ pair.snd ..) f.symm),
    Op.thenOp_act _ _ t_p.rep (s_p.base g).rep t h, Op.base_act]

end OAI.NumberTheory.Langlands.LatticeModifications.bounded
