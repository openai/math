module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Column
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection

/-! Point generators in a product with an independent factor -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] {X Y : Space k}

def dot (x : pt k ⟶ X) : Op X.toPt :=
  (Op.unit _).post x rfl

lemma dot_degree (x : pt k ⟶ X) : (dot x).HasDegree 0 :=
  (Op.unit_degree _).post _

variable [CycleAPI k]

lemma properDot (p : BProper X.toPt) (x : pt k ⟶ X) : BProper x :=
  .of_comp (BProper.id _) p.rep

lemma dot_mass (p : BProper X.toPt) (x : pt k ⟶ X) : sumOut (dot x) = Op.unit _ := by
  erw [dot, sumOut_post p (properDot p x)]
  exact Op.post_id _ (.id _)

variable [IsAlgClosed k] [OpDetectAPI k]

private lemma closed_point [Good X] (x : X.Pt) (d : iDim x = 0) :
    ∃ y : pt k ⟶ X, ptMap y (basePt k) = x := by
  have := CycleAPI.t0 X
  have h : IsClosed {x} := by
    refine isMax_iff_closed.mp fun z hz => ?_
    by_contra hn
    exact (iDim_nonneg z).not_gt
      ((iDim_lt (CycleAPI.dim_finite X) (lt_of_le_not_ge hz hn)).trans_le d.le)
  have : Nonempty (pt k ⟶ locus (closure {x})) := by
    by_contra n
    have e := OpDetectAPI.zero (Op.unit_degree (locus (closure {x}))) (fun y => (n ⟨y⟩).elim)
    apply germ_ne_zero x
    rw [← Op.unit_eval (ChowBM.germ x), e, Op.eval, Op.zero_act, LinearMap.zero_apply]
  obtain ⟨y⟩ := this
  exact ⟨y ≫ locus.incl _, by
    rw [ptMap_comp]
    exact (show closure {x} ⊆ {x} from h.closure_subset) (locus.mem _)⟩

variable [Good (pt k)] [ChowPointAPI k]

lemma dot_span (p : BProper X.toPt) (P : Submodule ℚ (Op X.toPt))
    (h : ∀ x : pt k ⟶ X, dot x ∈ P)
    (α : Op X.toPt) (d : α.HasDegree 0) :
    α ∈ P := by
  have := p.rep.source
  suffices grade X 0 ≤ P.map (Op.onClass (ptClass k) X.toPt) by
    obtain ⟨β,a,e⟩ := this (d.eval (ptClass_grade k))
    rwa [← (pt_duality k).ext e]
  rw [ch_grade_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,dx,rfl⟩
  obtain ⟨y,rfl⟩ := closed_point x dx
  have py := properDot p y
  have w := pushWeight_pos py (Eq.trans dx (iDim_pt _).symm)
  refine ⟨(pushWeight y (basePt k))⁻¹ • dot y,P.smul_mem _ (h _),?_⟩
  rw [map_smul]
  change _ • (dot y).eval _ = _
  erw [dot,Op.post_eval _ py p.rep, Op.unit_eval, ptClass, push_cl py,
    inv_smul_smul₀ w.ne']


omit [Good (pt k)] [ChowPointAPI k] [IsAlgClosed k] [OpDetectAPI k] in
lemma dot_split (p : BProper X.toPt) (q : BProper Y.toPt) (x : pt k ⟶ X ×ₛ Y) :
    dot x = (dot (x ≫ prod.fst)).post (pin X (x ≫ prod.snd)) rfl :=
  ((Op.unit _).post_post (properDot p (x ≫ prod.fst)) (pinProper q (x ≫ prod.snd) X)
    (((auxiliary q X).rep.comp p.rep)) rfl rfl rfl).symm

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
