module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Link
public import OAI.NumberTheory.Langlands.Bose.Placements

/-! # Partial maps commute through diagonal labels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Matrix Classical

variable {K I J : Type} [Field K] [Fintype I]
    {p : Price Space K} {s : Finset Space}

lemma Partial.mulVec_mul {M : Matrix J I ℤ} (h : Partial M) (x y : I → K) :
    let N := M.map (Int.castRingHom K)
    N *ᵥ (x*y) = (N *ᵥ x)*(N *ᵥ y) := by
  funext j
  by_cases e : ∃ i, M j i ≠ 0
  · obtain ⟨i,hi⟩ := e
    have hr (z : I → K) : ((M.map (Int.castRingHom K)) *ᵥ z) j = z i := by
      rw [mulVec,dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [h.bit _ _ hi]
      intro k _ hk
      simp [show M j k = 0 by by_contra he; exact hk (h.at_row _ he hi)]
    rw [Pi.mul_apply,hr,hr,hr]
    rfl
  · push Not at e
    simp [mulVec,dotProduct,e]

private lemma extend_right {x y z : Sheet Space (J → K)}
    (h : p.Weak s x y 0) (hz : z.support ⊆ s) :
    p.Weak s (x*z) (y*z) 0 :=
  h.zip hz (fun v => {
    toFun := (· * v)
    map_add' := by intros; exact add_mul ..
    map_smul' := by intros; funext; exact mul_assoc ..
  })

theorem Link.prod {M : Matrix J I K} (hM : ∀ x y, M *ᵥ (x*y) = (M *ᵥ x) * (M *ᵥ y))
    {v w : Sheet Space (I → K)} {v' w' : Sheet Space (J → K)}
    (h : Link p s v M v' 0) (k : Link p s w M w' 0)
    (hw : w.support ⊆ s) (hv : v'.support ⊆ s) :
    Link p s (v*w) M (v'*w') 0 := by
  have t : send M (v*w) = (send M v) * (send M w) := by
    change send _ (v.zipWith w _) = Sheet.zipWith _ _ _
    simp [send, Sheet.map_zipWith, Sheet.zipWith_map_left, Sheet.zipWith_map_right,hM]
  rw [Link,t]
  refine (extend_right h.weak (by simpa [support_send])).left ?_
  rw [mul_comm, mul_comm v' w']
  exact extend_right k.weak hv

variable [Fintype J] [SheetAPI] {τ} (hp : p.Law τ) (hz : τ.side = 0)
include hp hz

theorem Link.label_at {x} (hx : x ∈ s) {M : Matrix J I K}
    (hM : ∀ j i, τ.abs (M j i) ≤ 1) :
    Link p s (label x id) M (label x id) 0 := by
  rw [Link,send,label,Sheet.map_mk,label]
  refine hp.weak_single hz hx _ _ Mᵀ (fun i j => hM _ _) ?_
  intro i
  funext j
  simp [mulVec,dotProduct,Finset.sum_apply,eq_comm]


theorem Link.labels_at {M : Matrix J I K} (hM : ∀ j i, τ.abs (M j i) ≤ 1)
    (h : ∀ x y, M *ᵥ (x*y) = (M *ᵥ x) * (M *ᵥ y))
    {pts : Finset Space} (hne : pts.Nonempty) (hs : pts ⊆ s) :
    Link p s (labels pts id) M (labels pts id) 0 := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton x =>
    simpa [labels] using Link.label_at hp hz (hs (Finset.mem_singleton_self x)) hM
  | cons x t hx _ ih =>
    rw [labels, labels, Finset.prod_cons, Finset.prod_cons]
    have hx' := hs (Finset.mem_cons_self x _)
    have ht : t ⊆ s := fun _ hj => hs (by simp [hj])
    exact Link.prod h (Link.label_at hp hz hx' hM) (ih ht)
      ((support_labels t _).trans ht) (Sheet.support_single hx')

theorem Link.shift_labels {M : Matrix J I K} (hM : ∀ j i, τ.abs (M j i) ≤ 1)
    (h : ∀ x y, M *ᵥ (x*y) = (M *ᵥ x) * (M *ᵥ y))
    {pts : Finset Space} (hne : pts.Nonempty) (hs : pts ⊆ s)
    {a b c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b+c) :
    Link p s ((labels pts id).shift a) M ((labels pts id).shift b) c :=
  ((Link.labels_at hp hz hM h hne hs).shift a).weak.left
    (hp.weak_shift ((support_labels pts _).trans hs) hc hab)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
