module

public import OAI.NumberTheory.RankCircuits.QPrice.Width
public import OAI.NumberTheory.RankCircuits.QPrice.Push
import OAI.Logic.Equiv.ApplyEq

/-!
# Summing equivalent copies
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
  {T : I → X → K}

lemma val_copies (hs : s.Nonempty) (hL : L.supp ⊆ s) [Nonempty I] (R : X → K)
    (copies : ∀ i, ∃ e : X ≃ X, L.Local L e ∧ ∀ x, T i (e x) = R x) :
    let y := p.val L R + ↑(p.width s * Real.log (Fintype.card I))
    p.val L (∑ i, T i) ≤ y ∧
      (IsBlock s L T → y ≤ p.val L (∑ i, T i)) := by
  classical
  dsimp only
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  choose e loc eq using copies
  let r := tmul R (fun _ : I => 1)
  have h : (∑ i, T i) = push (fun q => e q.2 q.1) r := by
    funext x
    rw [Finset.sum_apply, View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r, tmul_apply, mul_one, Equiv.apply_eq_iff_eq_symm,
      Fintype.sum_ite_eq']
    rw [← eq i, Equiv.apply_symm_apply]
  have h' : tmul R (shared s I K) =
      push (Prod.map id (fun i (_ : s) => i)) r := by
    rw [View.push_tmul, View.push_id, push_shared]
  rw [h, ← p.val_shared s I, ← p.val_tmul, h']
  constructor
  · apply p.val_push_le_push
    rintro a ⟨x,i⟩ ⟨y,j⟩ _ _ hr
    by_cases ha : a ∈ s
    · obtain rfl : i = j := hr.2 ⟨a,ha⟩ rfl
      exact loc i a hr.1
    · exact L.rel_of_notMem (fun h => ha (hL h)) _ _
  · intro hb
    apply p.val_push_le_push
    rintro a ⟨x,i⟩ ⟨y,j⟩ hi hj hr
    by_cases ha : a ∈ s
    · have he := hb a ha i j _ _ hr
      rw [eq, eq] at he
      simp only [r, tmul_apply, mul_one] at hi hj
      obtain rfl := he hi hj
      exact ⟨by simpa using (loc i).symm a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun h => ha (hL h)) _ _,
        fun b e => (ha (e ▸ b.property)).elim⟩

lemma val_block_subtype (hs : s.Nonempty) (hb : IsBlock s L T)
    (P : I → Prop) [DecidablePred P] :
    p.val L (∑ i : {i // P i}, T i) ≤ p.val L (∑ i, T i) := by
  classical
  obtain ⟨a,ha⟩ := hs
  let keep (l : L.Leg a) := ∃ i, P i ∧ ∃ x, T i x ≠ 0 ∧ L.coord a x = l
  let f x : K := if keep (L.coord a x) then 1 else 0
  have hf : L.At a f := (L.at_coord a).then_apply (fun l => if keep l then 1 else 0)
  refine p.val_le_of_pull_mul L.local_id Function.injective_id hf.pure ?_ ?_
  · intro x; dsimp only [f]; split <;> simp
  · intro x
    rw [id_eq, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul,
      ← Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) (fun i => T i x),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T i x = 0
    · simp [h]
    have he : keep (L.coord a x) ↔ P i := by
      refine ⟨?_, fun hp => ⟨i,hp,x,h,rfl⟩⟩
      rintro ⟨j,hj,y,hy,e⟩
      obtain rfl := hb a ha j i y x ((L.coord_eq_iff ..).mp e) hy h
      exact hj
    simp [f, he, mul_ite]

end OAI.NumberTheory.RankCircuits.QPrice
