module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Sensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.PackProof
import OAI.NumberTheory.Langlands.AG.Op.FamilyIntegral
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Print

/-!
# Decoding by complementary powers
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

section
variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)]

lemma moment {X Y : Space k} {f : Y ⟶ X} {o : Op f} {ξ : A Y} {d : ℕ}
    (h : o.ProjLaw ξ (d+1)) (z : ∀ e, d < e → ξ ^ e = 0) (e : ℕ) :
    o.integral (ξ ^ e) = if e = d then 1 else 0 := by
  by_cases he : d < e
  · rw [ite_eq_right he.ne', z _ he, map_zero]
  have un : o.bundlePut ξ (Category.comp_id f) 0 1 = o := by
    change ((1 : A X).thenAs o _).thenAs (ξ ^ 0) _ = _
    rw [A.one_def, Op.unit_thenAs _ h.proper.rep, pow_zero, A.one_def,
      Op.thenAs_unit _ h.proper.rep]
  have v := (h.ops (.id _) (Category.comp_id f)).pair (by omega : e + 0 < _) 1
  simp only [un, Nat.add_zero, add_left_inj] at v
  exact v
end

open Classical
variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

lemma prodMirror [Subsingleton R.I] (e : Ray S i) :
    e.mirror = Op.caps (fun j => cap j ((rayEquiv S i) e j).rev) := by
  let v : Ray S i := fun u => (e u).rev
  have ve : v.exp = fun u => (S.profile i).dim u - e.exp u := by
    funext u
    simp [Ray.exp, v, Fin.rev]
  rw [Ray.mirror, ← ve, ← column_eq]
  refine congrArg Op.caps (funext fun j => ?_)
  obtain ⟨u, rfl⟩ := (atSlot S i).surjective j
  have h (f : Ray S i) : rayEquiv S i f (atSlot S i u) = f u :=
    congrFun ((rayEquiv S i).symm_apply_apply f) u
  rw [h, h]
  rfl

section slot
variable [ProjChowAPI R.k] [ChowModelAPI R.k]
  [ChernAPI R.k] [FlatAPI R.k] [CycleAPI R.k] [Good (pt R.k)] [ChowPointAPI R.k]

lemma slot (j : S.Aux) (u v : Fin ((S.profile j.1).dim j.2 + 1)) :
    (S.auxOrientSlot j).integral (cap j u.rev * cap j v) = if u = v then 1 else 0 := by
  let d := (S.profile j.1).dim j.2
  have h : (flatOp (ProjSpace (pt R.k) (S.auxIndex j)).toPt).ProjLaw
      (hyperplane (QC.free _ (S.auxIndex j))) (d+1) :=
    projLaw (QC.free_fin_hasRank (pt R.k) (d+1))
  rw [S.auxOrientSlot_eq _ (perfect j)]
  refine (Op.integral_thenAs _ _ h.proper (perfect j).proper _ _).trans ?_
  rw [cap, cap, ← map_mul, ← pow_add, ← mul_one (A.pull _ _),
    Op.integral_pull_mul _ (perfect j).proper, BEquiv.integral_one, mul_one,
    moment h (hpZero d)]
  have he : u.rev.val + v.val = d ↔ u = v := by simp [Fin.rev, d]; omega
  simp only [he]

lemma orthogonal [Subsingleton R.I] (e f : Ray S i) :
    S.auxOrient.integral (e.mirror * S.trimPower i f.exp) = if e = f then 1 else 0 := by
  have proper (j : S.Aux) : BProper (S.auxSlot j).toPt :=
    (perfect j).proper.comp (grass_proper (QC.free_fin_hasRank _ _).isBundle 1)
  rw [prodMirror, ← column_eq, Op.caps, Op.caps, ← Finset.prod_mul_distrib]
  simp only [← map_mul]
  rw [Shape.auxOrient, Op.integral_tuple _ proper]
  simp only [slot]
  split
  · subst f
    simp
  · next hef =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ((rayEquiv S i).injective.ne hef)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
end slot

variable [Good (pt R.k)] [MarkProper R.p R.k R.n R.E]
  [ChowModelAPI R.k] [ProjChowAPI R.k] [FlatAPI R.k] [ChernAPI R.k] [ChowPointAPI R.k]
  [CycleAPI R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E] [TrimOrientLaws R]

lemma decode [Subsingleton R.I] [Good (Packet S i a)] (y : Bundle S i a) (e : Ray S i) :
    push prod.fst (A.cap prod.snd e.mirror (cycle y)) = (y e).eval (ptClass R.k) := by
  have h := (prod.isPullback (bounded R.p R.k R.σ (S.profile i).word a) S.auxiliary).flip
  have g := TrimOrientLaws.aux S
  rw [cycle, LinearMap.comp_apply, assemble, LinearMap.sum_apply, map_sum, map_sum, map_sum]
  trans ∑ f, if e = f then (y f).eval (ptClass R.k) else 0
  · refine Finset.sum_congr rfl fun f _ => ?_
    change push _ (A.cap _ _ (((y f).thenAs
      ((Op.capOut (S.trimPower i f.exp) _ S.auxOrient).base h) rfl).eval (ptClass R.k))) = _
    rw [Op.thenAs_eval _ _ _ (g.rep.base h), Op.base_eval, Op.capOut_act _ g.rep,
      ← Module.End.mul_apply, ← map_mul, ← Op.cap_integral _ g, orthogonal,
      apply_ite (A.cap _), map_zero, map_one]
    split <;> rfl
  · simp

variable [GradeLaw (Space R.k)]

variable (R) in
public theorem sensor : Sensor R where
  assembles {_} {S i a X} b q proper x := by
    have fst : BProper (prod.fst : Packet S i a ⟶ _) :=
      (TrimOrientLaws.aux S).base (prod.isPullback _ _).flip
    have rep := ((pack R).proper S i a).rep
    have : Good (Packet S i a) := rep (.id_horiz _)
    have : Good X := proper.rep (.id_horiz _)
    obtain ⟨y, hy⟩ := ((pack R).bijective S i a).2 (push (prod.lift b q) (x.eval (ptClass R.k)))
    suffices imageBundle b q x = y by
      rw [this]
      apply (pt_duality _).ext
      erw [Op.post_eval _ proper rep]
      exact hy
    funext e
    apply (pt_duality _).ext
    have bp : BProper b := proper.comp fst
    erw [← decode y, hy, A.cap_push proper, ← push_comp proper fst, imageBundle,
      Op.post_eval _ bp bounded.proper.rep]
    change push b ((x.thenAs (A.pull q e.mirror) _).eval _) = _
    rw [Op.thenAs_eval _ _ _ (.id _), ← A.cap_id, A.cap_pull]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
