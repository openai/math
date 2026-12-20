module

public import OAI.NumberTheory.RankCircuits.QPrice.Direct

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}

lemma diagonal (hs : s.Nonempty) (t : I → K) :
    p.val (Layout.shared (Subtype.val : s → S) I) (push (fun i _ => i) t) =
      soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  classical
  have eq : push (fun i (_ : s) => i) t =
      ∑ i, fun x => if x = fun _ => i then t i else 0 := by
    funext x
    simp [View.push_apply, eq_comm]
  rw [eq, p.direct hs]
  · simp only [p.val_delta_mul]
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
  · intro a ha i j x y h hx hy
    have ex : x = fun _ => i := by by_contra n; exact hx (ite_eq_right n)
    have ey : y = fun _ => j := by by_contra n; exact hy (ite_eq_right n)
    subst x y
    exact h ⟨a,ha⟩ rfl

lemma le_diagonal (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a, a ∉ s → ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j)) :
    p.val L (push f t) ≤ soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr
  by_cases ha : a ∈ s
  · obtain rfl : i = j := hr ⟨a,ha⟩ rfl
    exact L.refl ..
  · exact h a ha i j hi hj

lemma diagonal_le (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a ∈ s, ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j) → i = j) :
    soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) ≤ p.val L (push f t) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr b e
  subst a
  exact h b b.property i j hi hj hr

lemma val_label (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f t) = soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) :=
  le_antisymm
    (p.le_diagonal hs _ _ fun a na i j _ _ => (h a i j).mpr (fun ha => (na ha).elim))
    (p.diagonal_le hs _ _ fun a ha i j _ _ r => (h a i j).mp r ha)

lemma val_uniform [Nonempty I] (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f (fun _ => 1)) = ↑(p.width s * Real.log (Fintype.card I)) := by
  rw [p.val_label hs f _ h, soft_const]
  simp [scaleBot]

lemma val_atom (a : S) (T : I → K) :
    p.val (Layout.atom a I) T =
      soft (p.width {a}) (fun i => scaleBot k (logBot (v (T i)))) := by
  simpa using p.val_label (L := Layout.atom a I) (s := {a}) (by simp) id T (by simp)

lemma val_wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.val (Layout.wire a b X) (wire X K) = ↑(p.dist a b * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have h : wire X K = push (fun x => (x,x)) (fun _ => 1) := by
    funext ⟨x,y⟩
    simp [View.push_apply, wire, ite_and]
  rw [h, dist_eq, Nat.card_eq_fintype_card]
  exact p.val_uniform (by simp) _ (by simp [Layout.wire, or_imp])

lemma width_mono {s t : Finset S} (h : s ⊆ t) : p.width s ≤ p.width t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [p.width_empty]
    exact p.width_nonneg _
  have : Nonempty (↥s) := hs.to_subtype
  have : Nonempty (↥t) := (hs.mono h).to_subtype
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)),
    ← WithBot.coe_le_coe, ← p.val_shared s Bool, ← p.val_shared t Bool,
    ← push_shared, ← push_shared]
  apply p.val_push_le_push
  intro a i j _ _ hr b e
  exact hr ⟨b,h b.property⟩ e

lemma dist_nonneg (a b : S) : 0 ≤ p.dist a b := p.width_nonneg _

lemma dist_comm (a b : S) : p.dist a b = p.dist b a := by
  classical
  rw [dist_eq, dist_eq, Finset.pair_comm]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.val L (T i) ≤ b) :
    p.val L (∑ i, T i) ≤ b + ↑(p.width s * Real.log (Fintype.card I)) :=
  (p.fold hs hL T).trans (soft_le_add_log_card (p.width_nonneg _) h)

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    p.val L (T + U) ≤ max (p.val L T) (p.val L U) + ↑(p.width s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    p.val_sum_le hs hL (T := ![T,U]) (b := max (p.val L T) (p.val L U))
      (by intro i; fin_cases i <;> simp)

lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, scaleBot k (logBot (v (T x))) ≤ b) :
    p.val L T ≤ b + ↑(p.width s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  have h₁ := p.le_diagonal (L := L) hs id T fun a ha _ _ _ _ =>
    L.rel_of_notMem (fun h => ha (hL h)) ..
  rw [View.push_id] at h₁
  exact h₁.trans (soft_le_add_log_card (p.width_nonneg _) h)

end OAI.NumberTheory.RankCircuits.QPrice
