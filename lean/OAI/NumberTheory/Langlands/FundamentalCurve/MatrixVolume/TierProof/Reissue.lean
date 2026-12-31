module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tip

/-! Rescale one ticket. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace TierProof

open Tip Rows

variable (L : Laws A a V)

open Classical in
def swap (r : Rows n ι τ) (x : τ) (t : Ticket n ι) : Rows n ι τ :=
  fun j => if j = x then t else r j

lemma swap_apply [DecidableEq τ] (r : Rows n ι τ) (x : τ) (t : Ticket n ι) (j : τ) :
    swap r x t j = if j=x then t else r j := by
  by_cases e : j=x <;> simp [swap,e]

lemma swap_ok {r : Rows n ι τ} (hr : Ok A r) (x : τ) {t} (ht : Ticket.Ok A t) :
    Ok A (swap r x t) := by
  intro j
  unfold swap
  split
  · exact ht
  · exact hr j

lemma bump_swap {r : Rows n ι τ} {x : τ} {i : ι} {c} (h : r x = .basic i c 1) (b : ℝ) :
    bump a (r.mat a D) x b =
      (swap r x (.basic i c (1+b))).mat a D := by
  classical
  ext j k : 1
  by_cases hj : j=x <;> by_cases hk : k=x <;>
    simp [mat,bump,single,hj,hk,Ne.symm,swap_apply,h,Ticket.basic]
  simp [diagVal,add_div,add_smul,add_assoc]

include L in
lemma rescale [Fintype τ] (hd : Herm A D) {r : Rows n ι τ} (hr : Ok A r)
    {x : τ} {i : ι} {q : ℝ} (hq : 0 < q) (h : r x = .basic i (Real.sqrt q)⁻¹ 1) (b : ℝ) :
    q * V.v (bump a (r.mat a D) x b) =
      V.v ((swap r x (L.special i q (q*(1+b)))).mat a D) := by
  classical
  let e : Without x ⊕ Unit ≃ τ := Equiv.ofBijective
    (Sum.elim Subtype.val (fun _ => x)) ⟨by
      rintro (j|_) (k|_) h
      · exact congrArg _ (Subtype.ext h)
      · exact (j.property h).elim
      · exact (k.property h.symm).elim
      · rfl, by
      intro j
      by_cases he : j=x
      · exact ⟨.inr (),he.symm⟩
      · exact ⟨.inl ⟨j,he⟩,rfl⟩⟩
  let r' : Rows n ι (Without x) := fun j => r j.val
  have key {t} (ht : Ticket.Ok A t) :
      V.v ((swap r x t).mat a D) = V.v ((r'.more t).mat a D) := by
    symm
    apply L.perm_rows (swap_ok hr x ht) hd e
    rintro (j|_)
    · exact ite_eq_right j.property
    · exact ite_eq_left rfl
  rw [bump_swap h,key (Ticket.ok_basic ..), key (L.ok_special ..)]
  exact L.more_scale (fun _ => hr _) hd i hq _

lemma run_swap (r : Rows n ι τ) (x : τ) (i : ι) (q w) (N : κ → ℕ) :
    (swap r x (L.special i q w)).run N N =
      swap (r.run N N) (.inl x) (L.special (.inl i) q w) := by
  classical
  funext z
  cases z with
  | inr j => exact (ite_eq_right Sum.inr_ne_inl).symm
  | inl j =>
    change Ticket.map Sum.inl (swap r x _ j) = _
    simp only [swap_apply, Sum.inl.injEq]
    split <;> rfl

lemma bound_swap [Fintype ι] [Fintype τ] {N : ι → ℕ} {f : τ → Copies N}
    (hf : Function.Injective f) (x : τ) (i : ι) (q : ℝ) {w C} (hc : 0 ≤ C) (hw : w ≤ C) :
    Bound A (swap ((many N N) ∘ f) x (L.special i q w)) (Fintype.card ι + (C+1)) := by
  classical
  let p := many (n := n) N N
  have hp : Bound A p (Fintype.card ι) := bound_many _ le_rfl
  constructor
  · exact swap_ok (fun _ => hp.ok _) x (L.ok_special ..)
  · calc
      _ ≤ ∑ j, ((p (f j)).mass + if j=x then 1 else 0) := by
        apply Finset.sum_le_sum
        intro j _
        rw [swap_apply]
        split
        · exact le_add_of_nonneg_left (hp.ok _).nonneg
        · exact le_add_of_nonneg_right le_rfl
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        refine add_le_add (le_trans ?_ hp.mass) (by linarith)
        rw [← Finset.sum_image (f := fun j => (p j).mass) hf.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hp.ok j).nonneg)
  · calc
      _ = ∑ j, if j=x then w-1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [swap_apply]
        split
        · rfl
        · exact sub_self _
      _ ≤ _ := by simp; linarith

end TierProof
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
