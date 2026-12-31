module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
public import Mathlib.Logic.Equiv.Basic

/-!
# The relations of adjacent transpositions

Any composable expression of crossings acts as permutation on fixed indices;
the correspondence depends only on the resulting permutation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Corr
open AG Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}
  [BM (Space k)] [Biv (Space k)]
  [Crossing p k n E]
  {u v w : List (Step n E)}

/-- A correspondence expression realizing a permutation (wire lookup:
target index → source index), using adjacent rank-one exchanges. -/
inductive Braid :
    {u v : List (Step n E)} → Corr p k u v → (ℕ → ℕ) → Prop
  | unit (u : List (Step n E)) : Braid (Corr.id p k u) _root_.id
  | crossing (A : List (Step n E)) (x y : Step n E) (B : List (Step n E)) (hx : x.rank = 1) (hy : y.rank = 1) :
      Braid (cross p k A x y B) (Equiv.swap A.length (A.length + 1))
  | comp {u v w : List (Step n E)} {α : Corr p k u v} {β : Corr p k v w} {σ τ} :
      Braid α σ → Braid β τ → Braid (thenCorr α β) (σ ∘ τ)

lemma Braid.cast {α : Corr p k u v} {σ} (h : Braid α σ)
    {u' v'} (e : u = u') (f : v = v') :
    Braid (Corr.cast e f α) σ := by subst u' v'; exact h

private lemma coords_swap_aux {ι : Type} (L R : List ι) (x y : ι) (i : ℕ) :
    (L ++ y::x::R)[i]? = (L ++ x::y::R)[Equiv.swap L.length (L.length+1) i]? := by
  by_cases hi : i < L.length
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      List.getElem?_append_left hi, List.getElem?_append_left hi]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
  match j with
  | 0 =>
    rw [Nat.add_zero, Equiv.swap_apply_left, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp
  | 1 =>
    rw [Equiv.swap_apply_right, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp
  | _+2 =>
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp

lemma swapIdx_coords (A : List (Step n E)) (x y : Step n E) (B : List (Step n E))
    (a) (i : ℕ) :
    (swapIdx A x y B a).coords[i]? =
      a.coords[Equiv.swap A.length (A.length + 1) i]? := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (Idxs.join A (x::y::B)).surjective a
  obtain ⟨⟨z,b⟩,rfl⟩ := (Idxs.join [x,y] B).surjective t
  obtain ⟨⟨c,d⟩,rfl⟩ := (Idxs.join [x] [y]).surjective z
  obtain ⟨c,rfl⟩ := (Idxs.singleton x).surjective c
  obtain ⟨d,rfl⟩ := (Idxs.singleton y).surjective d
  erw [swapIdx_join,swap2_join]
  erw [Idxs.coords_join,Idxs.coords_join,Idxs.coords_join,Idxs.coords_join,Idxs.coords_join,Idxs.coords_join]
  simpa using coords_swap_aux a.coords b.coords c.val d.val i

variable [CorrMatrix p k n E] [CrossingLaws p k n E]
  [ChainOrientation p k n E] [CorrMatrixLaws p k n E]

set_option backward.isDefEq.respectTransparency.types false in
lemma Braid.action {α : Corr p k u v} {σ} (h : Braid α σ) :
    α.HasDegree 0 ∧ ∃ e : Idxs u ≃ Idxs v,
      (∀ a b, loc α b a = if b = e a then 1 else 0) ∧
      (∀ a (i : ℕ), (e a).coords[i]? = a.coords[σ i]?) := by
  induction h with
  | unit =>
    refine ⟨id_degree, .refl _, fun _ _ => ?_, fun _ _ => rfl⟩
    rw [loc_id]
    exact Matrix.one_apply ..
  | crossing A x y B hx hy =>
    exact ⟨cross_degree A B hx hy, _, loc_cross A B hx hy, swapIdx_coords A x y B⟩
  | comp _ _ ih jh =>
    obtain ⟨ha,e,me,ce⟩ := ih
    obtain ⟨hb,f,mf,cf⟩ := jh
    refine ⟨thenCorr_degree ha hb, e.trans f, ?_, ?_⟩
    · intro a c
      rw [loc_thenCorr ha hb, Matrix.mul_apply]
      simp [me,mf]
    · intro a i
      rw [Equiv.trans_apply,cf,ce]; rfl

lemma Braid.unique {α β : Corr p k u v} {σ}
    (ha : Braid α σ) (hb : Braid β σ) : α = β := by
  obtain ⟨da,e,me,ce⟩ := ha.action
  obtain ⟨db,f,mf,cf⟩ := hb.action
  apply CorrMatrixLaws.inj da db
  ext b a
  have eq : e a = f a :=
    Idxs.coords_injective (List.ext_getElem? fun i => (ce a i).trans (cf a i).symm)
  rw [me,mf,eq]

omit [Crossing p k n E] [CrossingLaws p k n E] in
lemma right_eq_tensor {α : Corr p k u v} {i} (h : α.HasDegree i) :
    right w α = tensor α (Corr.id p k w) := by
  apply CorrMatrixLaws.inj (right_degree h) (by simpa using tensor_degree h (id_degree (u := w)))
  ext b a
  obtain ⟨⟨a,c⟩,rfl⟩ := (Idxs.join u w).surjective a
  obtain ⟨⟨b,d⟩,rfl⟩ := (Idxs.join v w).surjective b
  rw [loc_right h,loc_tensor h id_degree,loc_id,Matrix.one_apply]
  split <;> simp

omit [Crossing p k n E] [CrossingLaws p k n E] in
lemma left_eq_tensor {α : Corr p k u v} {i} (h : α.HasDegree i) :
    left w α = tensor (Corr.id p k w) α := by
  apply CorrMatrixLaws.inj (left_degree h) (by simpa using tensor_degree (id_degree (u := w)) h)
  ext b a
  obtain ⟨⟨c,a⟩,rfl⟩ := (Idxs.join w u).surjective a
  obtain ⟨⟨d,b⟩,rfl⟩ := (Idxs.join w v).surjective b
  rw [loc_left h,loc_tensor id_degree h,loc_id,Matrix.one_apply]
  split <;> simp

lemma cross_eq_tensor {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) :
    cross p k u x y v =
      tensor (Corr.id p k u) (tensor (bare p k x y) (Corr.id p k v)) := by
  erw [cross,left_eq_tensor (right_degree (bare_degree hx hy)),right_eq_tensor (bare_degree hx hy)]

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
