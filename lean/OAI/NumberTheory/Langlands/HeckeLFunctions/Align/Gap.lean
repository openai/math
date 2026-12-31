module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Bulge

/-!
# Open gap on a support compact
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

@[expose] public section

open FundamentalCurve TopologicalSpace
open scoped CompactlySupported
variable {Y : Type} [TopologicalSpace Y]

structure Gap (s : Compacts Y) (p q : C_c(Y, ℝ)) : Prop where
  left : tsupport p ⊆ (s : Set Y)
  right : tsupport q ⊆ (s : Set Y)
  lt (x) : x ∈ s → p x < q x

namespace Gap
variable {s : Compacts Y} {p q r : C_c(Y, ℝ)}

lemma trans (hp : Gap s p q) (hq : Gap s q r) : Gap s p r :=
  ⟨hp.left, hq.right, fun x hx => (hp.lt x hx).trans (hq.lt x hx)⟩

lemma le (h : Gap s p q) : p ≤ q := by
  intro x
  by_cases hx : x ∈ s
  · exact (h.lt x hx).le
  · have hp : p x = 0 := Classical.byContradiction fun hn => hx (h.left (subset_closure hn))
    have hq : q x = 0 := Classical.byContradiction fun hn => hx (h.right (subset_closure hn))
    rw [hp,hq]

lemma envelope (h : Gap s p q) (hp : 0 ≤ p) :
    (Pattern.bulge s p).Envelope (.bulge s q) := by
  have hq := hp.trans h.le
  have hf := Pattern.profile_bulge h.right
  refine ⟨⟨hf.continuous, ?_⟩,?_⟩
  · rw [hf.carrier,funext (Pattern.bulge_of_nonneg _ hq)]
    exact Set.Subset.antisymm h.right fun x hx =>
      subset_closure ((hp x).trans_lt (h.lt x hx)).ne'
  · intro x hx
    rw [Pattern.bulge_of_nonneg _ hp,Pattern.bulge_of_nonneg _ hq]
    rw [(Pattern.profile_bulge h.left).carrier] at hx
    exact h.lt x hx

lemma supports (h : Gap s p q)
    (hz : ∀ x, p x = 0 → q x = 0 → r x = 0) : tsupport r ⊆ (s : Set Y) := by
  refine Set.Subset.trans (b := tsupport p ∪ tsupport q) ?_ (Set.union_subset h.left h.right)
  refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_cases hp : p x = 0
  · exact .inr (subset_closure fun hq => hx (hz x hp hq))
  · exact .inl (subset_closure hp)

lemma middle (h : Gap s p q) : ∃ r, Gap s p r ∧ Gap s r q := by
  let r := (1/2 : ℝ) • (p+q)
  have hj : tsupport r ⊆ (s : Set Y) :=
    h.supports fun x hp hq => by change (1/2 : ℝ) * (p x + q x) = _; simp [hp,hq]
  refine ⟨r, ⟨h.left,hj,fun x hx => ?_⟩,⟨hj,h.right,fun x hx => ?_⟩⟩
  · change _ < (1/2 : ℝ) * (p x + q x)
    linarith [h.lt x hx]
  · change (1/2 : ℝ) * (p x + q x) < _
    linarith [h.lt x hx]

lemma halves (h : Gap s p q) :
    ∃ a b c d, Gap s a b ∧ 0 ≤ a ∧ Gap s c d ∧ 0 ≤ c ∧ a-d = p ∧ b-c = q := by
  obtain ⟨m,hp,hq⟩ := h.middle
  let a := m ⊔ 0
  let c := a - m
  refine ⟨a,c+q,c,a-p,⟨?_,?_,fun x hx => ?_⟩,le_sup_right,
    ⟨?_,?_,fun x hx => ?_⟩,sub_nonneg.mpr le_sup_left,by abel,by abel⟩
  · exact hp.supports fun _ _ hm => by simp [a,hm]
  · exact hq.supports fun _ hm he => by simp [c,a,hm,he]
  · change a x < a x - m x + q x
    linarith [hq.lt x hx]
  · exact hp.supports fun _ _ hm => by simp [c,a,hm]
  · exact hp.supports fun _ he hm => by simp [a,he,hm]
  · exact sub_lt_sub_left (hp.lt x hx) _

end Gap
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
