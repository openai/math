module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic

/-! # The tropical term of a system -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

open WithZero

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

lemma Test.span_bound (t : Test k R) {s : Set R} {c : t.Γ} (h : ∀ x ∈ s, t.val x ≤ c) :
    ∀ x ∈ Submodule.span k s, t.val x ≤ c := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (t.val.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left zero_le (t.val_algebraMap_le a)).trans hx

namespace System

variable (X Y : System k R) (t : Test k R)

/-- Maximum-value term of the system. -/
def term : Trop k R :=
  mx k X.fg.choose (X.span_full X.fg.choose_spec)

lemma bound_iff (c : t.Γ) :
    exp (eval t X.term) ≤ c ↔ ∀ x ∈ X.sub, t.val x ≤ c := by
  rw [term, exp_eval_mx, Finset.sup_le_iff]
  conv_rhs => rw [← X.fg.choose_spec]
  exact ⟨t.span_bound, fun h _ hx => h _ (Submodule.subset_span hx)⟩

lemma val_le {x} (hx : x ∈ X.sub) :
    t.val x ≤ exp (eval t X.term) := (X.bound_iff _ _).mp le_rfl x hx

lemma term_mono : Monotone (term : System k R → Trop k R) :=
  fun X Y h ↦ le_of_exp fun t ↦ (X.bound_iff _ _).mpr fun _ hx ↦ Y.val_le t (h hx)

lemma exists_max :
    ∃ x ∈ X.sub, t.val x = exp (eval t X.term) := by
  have h : ⊥ < exp (eval t X.term) := exp_pos
  have e := exp_eval_mx t _ (X.span_full X.fg.choose_spec)
  change exp (eval t X.term) = _ at e
  rw [e] at h
  obtain ⟨x, hx, -⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨y, hy, h⟩ := Finset.exists_mem_eq_sup _ ⟨x, hx⟩ t.val
  refine ⟨y, ?_, (e.trans h).symm⟩
  rw [← X.fg.choose_spec]
  exact Submodule.subset_span hy

lemma term_eq_mx (s : Finset R) (h : Submodule.span k (s : Set R) = X.sub) :
    X.term = mx k s (X.span_full h) := by
  refine ext_exp fun t ↦ ?_
  rw [exp_eval_mx]
  apply le_antisymm
  · rw [X.bound_iff, ← h]
    exact t.span_bound fun _ hx ↦ Finset.le_sup hx
  · exact Finset.sup_le fun _ hx ↦ X.val_le _ (h ▸ Submodule.subset_span hx)

lemma term_eq_tuple {ι : Type*} [Finite ι] (u : ι → R)
    (h : Submodule.span k (Set.range u) = X.sub) :
    X.term = Trop.of_tuple k u (X.span_full h) :=
  X.term_eq_mx _ (by rw [Set.Finite.coe_toFinset, h])

@[simp] lemma term_of_tuple {ι : Type*} [Finite ι] (u : ι → R) (h) :
    (of_tuple k u h).term = Trop.of_tuple k u h := term_eq_tuple _ _ rfl

@[simp] lemma term_single (u : Rˣ) : (single k u).term = prin k u :=
  term_eq_mx _ _ (by rw [Finset.coe_singleton, sub_single])

@[simp] lemma term_pencil (x : R) : (pencil k x).term = pair k x := by
  classical
  exact term_eq_mx _ _ (by rw [Finset.coe_insert, Finset.coe_singleton, sub_pencil])

@[simp] lemma term_one : (1 : System k R).term = 0 := by
  rw [← single_one, term_single, prin_one]

lemma term_sup : (X ⊔ Y).term = X.term ⊔ Y.term := by
  refine le_antisymm (le_of_exp fun t ↦ ?_)
    (sup_le (term_mono le_sup_left) (term_mono le_sup_right))
  rw [bound_iff, eval_sup, exp_sup]
  intro x hx
  obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := Submodule.mem_sup.mp hx
  exact (t.val.map_add _ _).trans (max_le_max (X.val_le t h₁) (Y.val_le t h₂))

lemma term_mul : (X * Y).term = X.term + Y.term := by
  refine ext_exp fun t ↦ ?_
  rw [map_add, exp_add]
  apply le_antisymm
  · rw [bound_iff, sub_mul, Submodule.mul_def]
    apply t.span_bound
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [_root_.map_mul]
    exact mul_le_mul' (X.val_le t hx) (Y.val_le t hy)
  · obtain ⟨x, hx, hx'⟩ := X.exists_max t
    obtain ⟨y, hy, hy'⟩ := Y.exists_max t
    rw [← hx', ← hy', ← _root_.map_mul]
    exact val_le _ _ (Submodule.mul_mem_mul hx hy)

lemma term_pow (n : ℕ) : (X ^ n).term = n • X.term := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, term_mul, ih, succ_nsmul]

lemma term_prod {ι : Type*} (s : Finset ι) (f : ι → System k R) :
    (∏ i ∈ s, f i).term = ∑ i ∈ s, (f i).term := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, term_mul, ih, Finset.sum_insert h]

lemma term_map {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    (X.map f).term = Trop.map f X.term := by
  obtain ⟨n, u, hu⟩ := X.exists_fin
  have hv : Submodule.span k (Set.range (f ∘ u)) = (X.map f).sub := by
    rw [sub_map, ← hu, Submodule.map_span, Set.range_comp]; rfl
  rw [X.term_eq_tuple u hu, (X.map f).term_eq_tuple _ hv, map_of_tuple]

end System
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
