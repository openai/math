module

public import OAI.NumberTheory.Langlands.Tensor.Joint.ResultsTransfer

/-! Stage at a number field: obtain means satisfying the constraints
for tensors over this field. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Joint

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


variable {X K A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Field K] [NumberField K] [Field A]

structure Good (H : Price X A) (j : K →+* A) (m : ∀ p, Mean (Pair X A p)) : Prop where
  marginal : ∀ p (v : FinPlace K), v.p = p →
    m p ((event j v).indicator (fun _ => 1)) = v.toPlace.weight
  budget : ∀ {α} [Finite α] (F : Format X α) (t), t ≠ 0 →
    (∀ a, IsIntegral ℤ (j (t a))) → ∀ r, 0 < r →
    (∀ p, m p (fun s => min 0 (loss H r F (j ∘ t) s)) = 0) ∧
    ∀ u : Finset Nat.Primes, ∑ p ∈ u, m p (loss H r F (j ∘ t)) ≤ r * ceilingArch t

/-- Weighted mixture of means at places over p. -/
private theorem blend {Y : Type} (p) (m : (FinPlace.placesOver K p) → Mean Y) :
    ∃ n : Mean Y, ∀ x (B : FinPlace K → ℝ), (∀ v, m v x = B v.val) →
      n x = ∑ v ∈ FinPlace.placesOver K p, v.toPlace.weight * B v := by
  let S := FinPlace.placesOver K p
  let b := Mean.finset univ (fun v : S => v.val.toPlace.weight)
    (fun v _ => v.val.toPlace.weight_pos.le)
    ((sum_coe_sort S (fun v => v.toPlace.weight)).trans (total K p))
  refine ⟨b.bind m, ?_⟩
  intro x B e
  unfold b
  rw [Mean.bind_apply,Mean.finset_apply]
  simp_rw [e]
  exact sum_coe_sort S (fun v => v.toPlace.weight * B v)

variable [CharZero A] [IsAlgClosure ℚ A] {H : Price X A}

theorem stage [WidthAPI]
    (h : H.IsAdelic .all (translations X)) (j : K →+* A) :
    ∃ m, ∀ {L : Type} [Field L] [NumberField L] (i : L →+* K), Good H (j.comp i) m := by
  choose f hf using extend j
  obtain ⟨μ,laws⟩ := h.laws j (fun v : FinPlace K => v.toPlace)
    (fun _ _ => Place.finite.inj) (fun _ => trivial)
    (fun v => (f v).comp j) (fun v => unit v.p)
    (fun v => v.cp_realizes _ (hf v) _ _)
  let S := FinPlace.placesOver K
  choose n event cost using fun p (w : S p) =>
    transfer h.toMetricLaw h.homogeneous j w _ (hf w) (laws.localLaw w)
      (p := p) ((FinPlace.mem_placesOver ..).mp w.2)
  choose m mean using fun p => blend p (n p)
  refine ⟨m,?_⟩
  intro L _ _ i
  constructor
  · intro p v hp
    exact (mean p _ _ (fun w => event p w i v)).trans (fiber i v hp)
  intro α _ F t ht hi r hr
  have hx := post_ne i ht
  have e p w := cost p w F _ hx hi r hr
  constructor
  · intro p
    refine (mean p _ (fun _ => 0) (fun w => (e p w).1)).trans ?_
    simp
  intro u
  rw [← ceiling_comp i]
  have bnd := laws.finite_product (h.homogeneous.over j) (fun v => hf v) (fun _ => rfl)
    hr F hx (s := u.biUnion S) (fun v _ a => int_bound j v (hi a))
  refine le_trans (le_of_eq ?_) bnd
  have dj : Set.PairwiseDisjoint (↑u) S :=
    fun _ _ _ _ ne => Finset.disjoint_left.mpr (fun _ a b =>
      ne (((FinPlace.mem_placesOver ..).mp a).symm.trans ((FinPlace.mem_placesOver ..).mp b)))
  rw [sum_biUnion dj]
  exact sum_congr rfl (fun p _ => mean p _ (fun v =>
    due (H.over j) ((f v).comp j) (μ v) r F (i ∘ t)) (fun w => (e p w).2))

end OAI.NumberTheory.Langlands.Tensor.Joint
