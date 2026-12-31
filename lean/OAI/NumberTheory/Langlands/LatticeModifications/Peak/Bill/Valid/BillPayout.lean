module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Invoice.InvoicePoly
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Budget.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Four
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadOps

/-!
# Variation bound for bills
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab MvPolynomial

namespace Bill
variable {σ : Type} {L : Lab σ} {d : Direction L} {R : Register d} {D : ℕ}
  {b : Bill d.desk} {B : Budget} {y : d.desk.ι → ℝ}

namespace Valid
variable (v : Valid d b B y) (price : R.Valid D (tariff D))
include v price

lemma pay_union (X a) {s t} (hs : s ⊆ (b.t : Set b.J)) (ht : t ⊆ (b.t : Set b.J))
    (disj : Disjoint s t) :
    R.payAt a (b.script (s ∪ t)) X =
    R.payAt a (b.script s) X + R.payAt a (b.script t) X := by
  have u := Set.union_subset hs ht
  unfold Register.payAt
  rw [price.read_blend (v.cheap _ u).sound (v.cheap _ hs).sound
    (v.cheap _ ht).sound (v.blend _ _ u disj),one_smul,map_add]

lemma pay_sum (X a) (s : Finset b.J) (hs : s ⊆ b.t) :
    R.payAt a (b.script s) X = ∑ j ∈ s, R.payAt a (b.script {j}) X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty,Finset.coe_empty]
      have h := v.pay_union price X a (Set.empty_subset _) (Set.empty_subset _) (by simp)
      rw [Set.union_empty] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | @insert j s hj ih =>
      obtain ⟨h1,h2⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hj,← ih h2,Finset.coe_insert,Set.insert_eq]
      exact v.pay_union price X a (Set.singleton_subset_iff.mpr h1)
        (Finset.coe_subset.mpr h2) (Set.disjoint_singleton_left.mpr hj)

variable {τ : Type} {M : Lab τ} {e : Direction M}
  {p : Invoice e} {l : b.Entry p} {g : e.desk.Hom d.desk}

lemma eval_entry (h : l.Good g) (X a) :
    eval (-rc a) (p.posted g R X) =
      ∑ j ∈ b.t, l.weight j * R.payAt a (b.script {j}) X := by
  classical
  simp only [Entry.weight,Finset.sum_mul]
  rw [Finset.sum_comm,Invoice.posted_pay]
  unfold Invoice.read
  refine Finset.sum_congr rfl fun i hi => ?_
  have sub := h.sub i hi
  have eq := price.read_agree (g.sound (h.eligible i hi).sound)
    (v.cheap _ sub).sound (h.agree i hi) X
  let s := b.t.filter (· ∈ l.mark i)
  have mark : (s : Set b.J) = l.mark i := by
    ext x
    rw [Finset.mem_coe,Finset.mem_filter]
    exact ⟨And.right,fun hx => ⟨sub hx,hx⟩⟩
  dsimp only
  rw [Register.payAt,eq,← Register.payAt,← mark,v.pay_sum price X a s (Finset.filter_subset _ _),
    Finset.mul_sum]
  unfold s
  rw [Finset.sum_filter,mark]
  simp [Set.indicator,ite_mul]

variable {ι : Type} {N : Lab ι} {u : Direction N}
  {q : Invoice u} {r : b.Entry q} {k : u.desk.Hom d.desk}

/-- Peak/X reference payment discrepancy. -/
lemma discrepancy (cap : R.Counts D) (hp : l.Good g) (hq : r.Good k)
    {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ j ∈ b.t, ‖l.weight j - r.weight j‖ ≤ δ)
    (X a) :
    ‖eval (-rc a) (p.posted g R X) - eval (-rc a) (q.posted k R X)‖ ≤
      (B.margin D * δ) * (R.home.P.fare (rc a + ic y) X).m := by
  have nn : 0 ≤ (tariff D).bill B.tag B.r :=
    Tariff.bill_nonneg _ _ (v.cheap _ (Set.empty_subset _)).pos.le
  rw [v.eval_entry price hp,v.eval_entry price hq,← Finset.sum_sub_distrib,
    Budget.margin,abs_of_nonneg nn,mul_comm _ δ,mul_assoc,mul_assoc (4:ℝ)]
  simp only [← sub_mul]
  refine four_weighted _ (fun j => l.weight j - r.weight j) ?_ hδ hw
  intro t ht
  rw [← v.pay_sum price X a t ht]
  exact cap.bound (v.cheap _ (Finset.coe_subset.mpr ht)) a X

end Valid
end Bill
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
