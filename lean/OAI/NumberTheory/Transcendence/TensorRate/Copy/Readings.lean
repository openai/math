module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.OperatorBounds

/-!
# Copying: edge cases and extracting readings

Parts generalized from Copy.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor Interpolation
open scoped Classical

public lemma readable : Readable := by
  intro S X J L s z P h
  have e (i : L.Leg s) : ∃ j,
      (∀ x k, P x k → L.coord s x = i → j = k) ∧
        ((∀ x k, P x k → L.coord s x ≠ i) → j = z) := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm),
        fun g => (g x j hx rfl).elim⟩
    exact ⟨z,fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim, fun _ => rfl⟩
  choose f hf hz using e
  refine ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl,
    fun y g => hz _ (fun x j hp he => g x j hp ((L.coord_eq_iff ..).mp he))⟩

variable {E : Type}

def vacant : Bundle E where
  J := Empty
  P _ := Unit
  A _ := Unit
  loc i := Empty.elim i

public lemma restrict {S X Y F : Type} [CommSemiring F] [Finite X]
    {L : Layout S X} {M : Layout S Y} {x : X → F} {y : Y → F}
    {f : Y → X} (hf : M.Local L f) {m : Y → F} (hm : M.Pure m)
    (h : ∀ v, y v = x (f v) * m v) : L.Res x M y := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

variable (K : Type) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public lemma simple {s a : Finset E} {y : E} (ha : insert y a ⊆ s)
    (h : y ∈ a ∨ a.card = 1) {R cap err : ℝ} (hc : 0 ≤ cap) (he : 0 ≤ err) :
    CopyAtSite K s a y R cap err := by
  intro X J _ _ _ _ j
  let r : Bundle E := vacant
  have : IsEmpty r.J := inferInstanceAs (IsEmpty Empty)
  obtain ⟨o,ho⟩ : ∃ o : a, y ∈ a → o.1 = y := by
    by_cases hy : y ∈ a
    · exact ⟨⟨y,hy⟩,fun _ => rfl⟩
    have hne : a.Nonempty := Finset.card_pos.mp (by rw [h.resolve_left hy];decide)
    exact ⟨hne.to_subtype.some, fun hy' => (hy hy').elim⟩
  let q : Lookup a J r := fun v => decide (v.1.2 = v.1.1 o ∧ v.1.2 ∈ Set.range j)
  let L := output (stations a J) y J r
  obtain ⟨D,t,n,supply,charge,hD,card⟩ :
      ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
        (stations (insert y a) D).Res (shared _ _ K) L (fun v => if q v then 1 else 0) ∧
        W (insert y a) * bits D = (W (insert y a) - W a) * bits J ∧
        (y ∈ a → Subsingleton D) ∧ Nat.card D ≤ Nat.card J := by
    by_cases hy : y ∈ a
    · refine ⟨Unit,inferInstance,inferInstance,?_, by simp [Finset.insert_eq_of_mem hy,bits_subsingleton],
        fun _ => inferInstance, by simpa using (show 1 ≤ Nat.card J from Nat.card_pos)⟩
      refine restrict (L.local_const _ (fun _ => ())) (m := fun v => if q v then 1 else 0)
        (Layout.At.pure (s := y) ?_) (by simp [shared])
      intro v w e
      simp only [q,e.1.2 rfl,e.1.1 o (ho hy).symm]
    have h₁ := h.resolve_left hy
    have singleton : a = {o.val} := by
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h₁
      have e : o.val = x := Finset.mem_singleton.mp (hx ▸ o.property)
      rwa [e]
    have hw : W a = 0 := by rw [singleton,W_singleton]
    refine ⟨J,inferInstance,inferInstance,?_, by rw [hw,sub_zero], fun h => (hy h).elim, le_rfl⟩
    refine restrict
      (f := fun v i => if i.val = y then v.1.2 else v.1.1 o) ?_
      (m := fun v => if v.1.2 ∈ Set.range j then 1 else 0) (Layout.At.pure (s := y) ?_) ?_
    · rintro x v w e i rfl
      dsimp only
      split
      next h => exact e.1.2 h
      next h =>
        have g := (Finset.mem_insert.mp i.property).resolve_left h
        exact e.1.1 o (Finset.mem_singleton.mp (singleton ▸ g))
    · intro v w e; simp only [e.1.2 rfl]
    · intro v
      by_cases g : v.1.2 = v.1.1 o
      · simp [q,shared,g]
      simp only [q, decide_eq_true_eq, g, false_and, ite_false, shared]
      rw [ite_eq_right,zero_mul]
      intro k
      have ne : o.val ≠ y := fun e => hy (e ▸ o.property)
      specialize k ⟨y,by simp⟩ ⟨o.val,Finset.mem_insert_of_mem o.property⟩
      exact g (by simpa [ne] using k)
  refine ⟨r,q,D,t,n,MaskBounds.slip ?_ ha⟩
  exact {
    returned := ⟨fun i => isEmptyElim i,fun i => isEmptyElim i,
      by simpa [Bundle.load]⟩
    at_readers i := isEmptyElim i
    good x d k := by
      by_cases h : d = j x <;> simp [q,h,Bundle.Agree]
    sparse _ h := (of_decide_eq_true h).2
    supply := supply
    charge := by rw [charge]; simpa [Bundle.charge]
    local_case hy := by
      have : (⟨y,hy⟩ : a) = o := Subtype.ext (ho hy).symm
      exact ⟨inferInstance,hD hy,by simp [q,this]⟩
    wire_case _ := ⟨inferInstance,card⟩
  }

end OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
