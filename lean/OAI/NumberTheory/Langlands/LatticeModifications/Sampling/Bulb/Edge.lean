module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Accounting
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-!
# Compatibility of special-fiber classes with transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y E S : Space k} [ChowBM k]

/-- Edge from special fiber into total space. -/
def Edge (t : (QC.unit X).Sec) (i : Y ⟶ X) : Prop := Carries i t.zeroSet

namespace Edge

variable {t : (QC.unit X).Sec} {s : (QC.unit E).Sec}
  {i : Y ⟶ X} {j : S ⟶ E} {a : X ⟶ E} {b : Y ⟶ S}

lemma carries (h : Edge t i) : Carries i t.zeroSet := h

lemma intro [CarrierAPI k] (hi : ClosedImm i) (hr : Set.range (ptMap i) = t.zeroSet) :
    Edge t i := by
  rw [Edge, ← hr]
  exact hi.carries

lemma base [Biv (Space k)] (h : Edge s j) (p : IsPullback b i j a) : Edge (s.pull a) i := by
  erw [Edge]
  exact s.zeroSet_pull a ▸ h.carries.base p

section
variable (t u : (QC.unit X).Sec)

omit [ChowBM k] in
lemma mul_eq_map :
    t * u = (t.tensor u).map (QC.tensorLid _).hom := rfl

omit [ChowBM k] in
lemma pow_zeroSet {n : ℕ} (hn : 0 < n) : (t ^ n).zeroSet = t.zeroSet := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]
  | succ n _ ih =>
    rw [pow_succ, mul_eq_map, QC.Sec.zeroSet_iso, QC.Sec.zeroSet_tensor, ih, Set.union_self]

end

lemma pow (h : Edge t i) {n : ℕ} (hn : 0 < n) : Edge (t ^ n) i := by
  rw [Edge, pow_zeroSet _ hn]
  exact h

omit [ChowBM k] in
lemma rank (X : Space k) : (QC.unit X).HasRank 1 := (QC.Line.one X).isLine

variable [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]

lemma proper (h : Edge t i) : BProper i := h.carries.proper

lemma across (hx : Edge t i) (he : Edge s j)
    (w : b ≫ j = i ≫ a) (ha : BProper a) : BProper b :=
  .of_comp (w ▸ hx.proper.comp ha) he.proper.rep

variable [Good X] [Good E]

lemma eval_pow (h : Edge t i) {n : ℕ} (hn : 0 < n) (x : CH X) :
    (eulerAt (t ^ n) i).eval x = (n : ℚ) • (eulerAt t i).eval x := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, Nat.cast_one, one_smul]
  | succ n hn ih =>
    have r := rank X
    have z := (pow_zeroSet t hn).le
    rw [pow_succ, mul_eq_map, eulerAt_iso (r.tensor r) r _ h.carries
      (by rw [QC.Sec.zeroSet_tensor]; exact Set.union_subset z subset_rfl),
      eulerAt_tensor r r _ _ h.carries z subset_rfl, Nat.cast_succ, add_smul, one_smul, ← ih]
    simp only [Op.eval, Op.add_act, LinearMap.add_apply]

lemma eval_pull [Good S] (he : Edge s j)
    {d} (p : IsPullback b i j a) (ha : BFlat a d) (x : CH E) :
    (eulerAt (s.pull a) i).eval (pull a x) = pull b ((eulerAt s j).eval x) := by
  have r := he.proper.rep
  rw [pull, pull, ← eulerAt_base (rank E) s he.carries subset_rfl p, ← flatOp_base ha p.flip,
    ← Op.thenAs_eval _ _ rfl (r.base p),
    Op.interchange _ _ r ha.rep p p.w, Op.thenAs_eval _ _ _ (ha.rep.base p.flip)]

lemma eval_push (hx : Edge t i) (he : Edge s j)
    (w : b ≫ j = i ≫ a) (ha : BProper a) (ht : t = s.pull a) (x : CH X) :
    push b ((eulerAt t i).eval x) = (eulerAt s j).eval (push a x) := by
  subst t
  have p := pb.isPullback j a
  let c := pb.lift b i w
  have e : c ≫ pb.snd j a = i := rfl
  have h := he.base p
  have hc : BProper c := .of_comp (e ▸ hx.proper) h.proper.rep
  have := hx.proper.rep.source
  have := he.proper.rep.source
  have := h.proper.rep.source
  rw [Bulb.eval_push p ha, ← Op.base_eval, eulerAt_base (rank E) s he.carries subset_rfl p]
  erw [← eulerAt_post (rank X) _ hx.carries subset_rfl h.carries subset_rfl c e,
    Op.post_eval _ hc h.proper.rep, ← push_comp hc (ha.base p.flip)]
  rfl

lemma grade (h : Edge t i) {z : ℤ} {x : CH X} (hx : x ∈ grade X z) :
    (eulerAt t i).eval x ∈ grade Y (z - 1) :=
  (eulerAt_degree (rank X) t h.carries subset_rfl).eval hx

end Edge
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
