module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Storm
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Ice bank API, pooled score tools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

variable {K : Type} [Group K] [TopologicalSpace K]
variable (L : T.Level)

abbrev Sea [MetricSpace B.model.R] (K : Type) [Group K] [TopologicalSpace K] :=
  Bank (W := L.wires) B.model L.frame L.score K

/-- Ice consists of the completed endomorphisms on each finite word.
Fixed arrows come from the corresponding stage level. -/
structure Arctic (ρ : K →ₜ* T.K) [MetricSpace B.model.R] (ω : L.Sea K) : Prop where
  ice (w : B.pool.Word) (f : Mor w.baseObj w.baseObj) :
    B.put w f ∈ ω.ice w.rows ↔ f ∈ range (full (T:=T)).liftArrow
  fixed (w : B.pool.Word) {f} : B.put w f ∈ ω.ice w.rows →
    (∀ g, ω.tr g (B.put w f) = B.put w f) → f ∈ range L.liftArrow
  cold {w x} : (full (T:=T)).score.rat x → x ∈ B.model.onWord w → x ∈ ω.ice w
  turn (g) {x} : (full (T:=T)).score.rat x →
    ω.tr g x = (full (T:=T)).score.tr (1,ρ g) x

section
variable [L.CoreScores] (w : B.pool.Word)
include L

-- Preferred syntax B.put even when working with scores, as we
-- often need to move between levels.

theorem put_pres :
    L.wires.score.Pres L.score (L.wires.size w.baseObj)⁻¹ (B.put w) :=
  L.frame_good.pres w

theorem put_inj : Function.Injective (B.put w) := L.frame_good.inj _

theorem put_on (f) : B.put w f ∈ B.model.onWord w.rows := L.frame_good.mem ..

theorem put_of {x} (h : x ∈ B.model.onWord w.rows) : ∃ f, B.put w f = x :=
  L.frame_good.exists_put _ h

theorem put_aid : B.put w (aid _) = 1 := L.frame_good.aid _

theorem put_zero : B.put w 0 = 0 := L.frame_good.zero _

theorem put_add (f g) : B.put w (f+g) = B.put w f + B.put w g :=
  L.frame_good.add ..

theorem put_sub (f g) : B.put w (f-g) = B.put w f - B.put w g :=
  L.frame_good.sub ..

theorem put_seq (f g) : B.put w (f ≫ₐ g) = B.put w g * B.put w f :=
  L.frame_good.seq ..

theorem put_move (p) (f) : B.model.move p (B.put w f) = B.put (w.move p) f :=
  L.frame_good.move ..

theorem put_pair (v) (d) (f g) : B.put (w.pair v d) (f ⊗ₐ g) = B.put w f * B.put v g :=
  L.frame_good.pair ..

theorem put_pad (v) (d) (f) : B.put (w.pair v d) (f ▷ₐ v.baseObj) = B.put w f := by
  rw [L.put_pair,L.put_aid,mul_one]

theorem put_cover (x) : ∃ w f, B.put w f = x := L.frame_good.cover x

theorem put_pair_cover (x y) : ∃ w f g, B.put w f = x ∧ B.put w g = y := by
  obtain ⟨u,f⟩ := B.model.cover x
  obtain ⟨v,g⟩ := B.model.cover y
  obtain ⟨w,e⟩ := B.pool.exists_word (u ∪ v)
  obtain ⟨_,f⟩ := L.put_of w (e.symm ▸ B.model.mono Finset.subset_union_left f)
  obtain ⟨_,g⟩ := L.put_of w (e.symm ▸ B.model.mono Finset.subset_union_right g)
  exact ⟨_,_,_,f,g⟩

theorem put_rank_agree (M : T.Level) [M.CoreScores] :
    L.score.rank = M.score.rank := by
  funext x
  obtain ⟨w,f,rfl⟩ := L.put_cover x
  rw [(L.put_pres w).rank,(M.put_pres w).rank]
  rfl

end

private theorem topRing [L.CoreScores] [MetricSpace B.model.R]
    (e : ∀ x y, dist x y = L.score.rank (x-y)) :
    IsTopologicalRing B.model.R where
  continuous_mul := by
    refine (LipschitzWith.of_dist_le_mul (K:=2) ?_).continuous
    rintro ⟨a,b⟩ ⟨c,d⟩
    refine le_trans (dist_triangle _ (a*d) _) ?_
    rw [Prod.dist_eq,NNReal.coe_ofNat,two_mul]
    refine add_le_add (le_trans ?_ (le_max_right ..)) (le_trans ?_ (le_max_left ..))
    · rw [e,e,← mul_sub]; exact L.score.mul.rank_right ..
    · rw [e,e,← sub_mul]; exact L.score.mul.rank_left ..

  continuous_add := by
    refine (LipschitzWith.of_dist_le_mul (K:=2) ?_).continuous
    intro x y
    rw [Prod.dist_eq,NNReal.coe_ofNat,two_mul,e,e,e,add_sub_add_comm]
    exact le_trans (L.score.rank_add ..) (add_le_add (le_max_left ..) (le_max_right ..))
  continuous_neg := by
    refine (Isometry.of_dist_eq ?_).continuous
    intro x y
    rw [e,e,← neg_sub' , Scores.rank_neg]

theorem arctic_metric [L.CoreScores] [L.score.Sylvester] :
    ∃ (_ : MetricSpace B.model.R), IsTopologicalRing B.model.R ∧
      Debit B.model.R ∧ ∀ x y, dist x y = L.score.rank (x-y) := by
  let := L.score.rankMetric
  have h : ∀ x y, dist x y = L.score.rank (x-y) := fun _ _ => rfl
  refine ⟨_, L.topRing h, ⟨fun a b => ?_, ?_⟩, h⟩
  · rw [h,h,sub_zero]
  · intro d c x ca dx cx
    simpa only [h,sub_zero,ca,dx,cx,Scores.rank_zero,add_zero] using L.score.sylvester c d x

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
