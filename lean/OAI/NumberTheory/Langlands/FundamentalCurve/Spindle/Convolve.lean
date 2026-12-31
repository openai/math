module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
public import OAI.NumberTheory.Langlands.SegmentSat
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.Degree.HNMatch
import OAI.NumberTheory.Langlands.Sq.SqLength

/-!
# Height law of a saturated product cell
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith MeasureTheory
open scoped Ac

variable {R : Arith} [R.Compatible]

private theorem distribution {X Y : R.G} (L : Form X) (e : IsoA X Y) (B : R.Bundle)
    {q : Sq X B.gen} (s : L.Segment B.form q)
    {p : Degree (Sb Y)} (z : ∀ K, p (e.hom.push K) = L.d K)
    {a b} (lo : e.hom.push q.lo = a) (hi : e.hom.push q.hi = b)
    (h : a ≤ b) (ha hb) :
    (p.slice h ha hb).hn.law = B.slope := by
  subst a b
  let f : B.Cut → RankIcc h := fun x => ⟨_, e.hom.push_mono (q.lo_le_pull x),
    e.hom.push_mono (q.pull_le_hi x)⟩
  have surj (y : RankIcc h) : ∃ x, f x = y := by
    obtain ⟨K,k⟩ : ∃ K, e.hom.push K = y.val := e.sub.surjective y.val
    exact ⟨q.push K, RankIcc.ext (by
      change e.hom.push _ = _
      rw [q.pull_push_of_mem (e.hom_monic.push_le_push.mp (k.symm ▸ y.lower))
        (e.hom_monic.push_le_push.mp (k.symm ▸ y.upper)), k])⟩
  apply Degree.profit_eq_iff_law_eq.mp
  funext t
  have match' (x) : (p.slice h ha hb).net t (f x) = B.degree.net t x := by
    have r (p) : rk (e.hom.push p) = rk p := (len _).sb_push_monic e.hom_monic p
    rw [Degree.net, Degree.net, RankIcc.rk_eq, Degree.slice_apply]
    dsimp only [f]
    rw [r,r,q.rk_pull,add_sub_cancel_right,z,z,s.d_pull,
      add_comm (L.d _), ← EReal.coe_toReal (L.d_ne_top _) s.lo,
      EReal.add_sub_cancel_right, B.d_form,
      B.degree_apply]
  apply le_antisymm
  · apply Degree.profit_le
    intro y
    obtain ⟨x,rfl⟩ := surj y
    rw [match']
    exact Degree.net_le_profit ..
  · exact B.degree.profit_le (fun x => match' x ▸ Degree.net_le_profit _ t (f x))

omit [R.Compatible] in
private theorem realizeBlock {X : R.G} (L : Form X) {a b}
    (l : L.d a ≠ ⊥) (u : L.d b ≠ ⊥) (h : a ≤ b) :
    ∃ (B : R.Bundle) (q : Sq X B.gen), L.Segment B.form q ∧ q.lo = a ∧ q.hi = b := by
  obtain ⟨M,hM⟩ := L.exists_segment (Sq.interval a b)
    (by rw [Sq.interval_lo h]; assumption) (by rw [Sq.interval_hi a b]; assumption)
  exact ⟨M.rep, Sq.interval a b, by erw [Form.form_rep]; exact hM,
    Sq.interval_lo h, Sq.interval_hi a b⟩

theorem cell_convolution {X Y Z : R.G} (L : Form X) (M : Form Y)
    (e : IsoA (X ⊗ₒ Y) Z) {p : Degree (Sb X)} {q : Degree (Sb Y)} {k : Degree (Sb Z)}
    (left : ∀ K, p K = L.d K) (right : ∀ K, q K = M.d K)
    (joint : ∀ K, k K = ((L.tensor M).reframe e).d K)
    {A B C D} (a : A ≤ B) (b : C ≤ D)
    (c : e.hom.push (A.tensor D) ⊔ e.hom.push (B.tensor C) ≤ e.hom.push (B.tensor D))
    (a₁ a₂ b₁ b₂ c₁ c₂) :
    (k.slice c c₁ c₂).hn.law =
      (p.slice a a₁ a₂).hn.law ∗ (q.slice b b₁ b₂).hn.law := by
  obtain ⟨P,i,h,il,iu⟩ := realizeBlock L (left _ ▸ a₁) (left _ ▸ a₂) a
  obtain ⟨Q,j,g,jl,ju⟩ := realizeBlock M (right _ ▸ b₁) (right _ ▸ b₂) b
  rw [distribution L (.refl _) P h (p := p) (by simpa using left)
      (by simpa using il) (by simpa using iu) a,
    distribution M (.refl _) Q g (p := q) (by simpa using right)
      (by simpa using jl) (by simpa using ju) b, ← Compatible.convolution]
  have z := h.tensor g
  rw [Bundle.tensor_form] at z
  exact distribution _ e (P.tensor Q) z
    (fun K => by rw [joint, Form.d_reframe_push])
    (by rw [Sq.tensor_lo, il, ju, iu, jl, Mor.push_sup])
    (by rw [Sq.tensor_hi,iu,ju]) ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
