module

public import OAI.NumberTheory.Langlands.LMS.Grading

/-!
# Grading rules

* Block-lattice naturality from the cut formula (act, sum, tensor).
* Associativity & interchange of grading on triples.
* Lower shear and join/meet.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open scoped Ac
variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B D E : Row C}

section naturality

variable {C' : Ac} [Tensor C'] [Rows C'] {b : Bool} (T : LMS C' b)
  {A' B' : Row C'} (h : A.Same B) (k : A'.Same B')
  (F : S h.sum → T k.sum) (f : S A → T A') (g : S B → T B')

/-- Projection is natural for block-compatible join-preserving maps. -/
theorem proj_naturality (hs : ∀ z w, F (z ⊔ w) = F z ⊔ F w)
    (hp : ∀ x y, F (S.sum h x y) = T.sum k (f x) (g y)) (z : S h.sum) :
    T.proj k (F z) = f (S.proj h z) := by
  have hm : Monotone F := fun _ _ hz => sup_eq_right.mp (by rw [← hs, sup_eq_right.mpr hz])
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  have hh := T.sup_sum_cut k ((hp ..).ge.trans (hm hy)) ((hm hx).trans (hp ..).le)
  rw [← hp, ← hs, S.sup_sum_cut _ hy hx, hp, sum_inj] at hh
  exact hh.1.symm

/-- Restriction is natural for block-compatible meet-preserving maps. -/
theorem rest_naturality (hs : ∀ z w, F (z ⊓ w) = F z ⊓ F w)
    (hp : ∀ x y, F (S.sum h x y) = T.sum k (f x) (g y)) (z : S h.sum) :
    T.rest k (F z) = g (S.rest h z) := by
  have hm : Monotone F := fun _ _ hz => inf_eq_left.mp (by rw [← hs, inf_eq_left.mpr hz])
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  have hh := T.inf_sum_cut k ((hp ..).ge.trans (hm hy)) ((hm hx).trans (hp ..).le)
  rw [← hp, ← hs, S.inf_sum_cut _ hy hx, hp, sum_inj] at hh
  exact hh.2.symm

end naturality

section

variable (h : A.Same B)

theorem proj_act_sum (e : A.Iso D) (i : B.Iso E) (z : S h.sum) :
    S.proj (h.via e i) (S.act (e.sum i h) z) = S.act e (S.proj h z) :=
  S.proj_naturality S h _ _ _ _ (S.act_sup _) (S.act_sum e i h) _

theorem rest_act_sum (e : A.Iso D) (i : B.Iso E) (z : S h.sum) :
    S.rest (h.via e i) (S.act (e.sum i h) z) = S.act i (S.rest h z) :=
  S.rest_naturality S h _ _ _ _ (S.act_inf _) (S.act_sum e i h) _

theorem proj_act_sumMul (z : S h.sum) (w : S D) :
    S.proj (h.mul (.refl D)) (S.act (.sumMul h D) (S.mul z w)) =
      S.mul (S.proj h z) w :=
  S.proj_naturality S h _ (fun z => S.act (.sumMul h D) (S.mul z w))
    (fun x => S.mul x w) (fun y => S.mul y w)
    (by intros; rw [mul_sup_left, act_sup]) (fun _ _ => S.act_sumMul ..) z

theorem proj_act_mulSum (w : S D) (z : S h.sum) :
    S.proj ((Row.Same.refl D).mul h) (S.act (.mulSum D h) (S.mul w z)) =
      S.mul w (S.proj h z) :=
  S.proj_naturality S h _ (fun z => S.act (.mulSum D h) (S.mul w z)) (S.mul w) (S.mul w)
    (by intros; rw [mul_sup_right, act_sup]) (S.act_mulSum h w) z

theorem rest_act_sumMul (z : S h.sum) (w : S D) :
    S.rest (h.mul (.refl D)) (S.act (.sumMul h D) (S.mul z w)) =
      S.mul (S.rest h z) w :=
  S.rest_naturality S h _ (fun z => S.act (.sumMul h D) (S.mul z w))
    (fun x => S.mul x w) (fun y => S.mul y w)
    (by intros; rw [mul_inf_left, act_inf]) (fun _ _ => S.act_sumMul ..) z

theorem rest_act_mulSum (w : S D) (z : S h.sum) :
    S.rest ((Row.Same.refl D).mul h) (S.act (.mulSum D h) (S.mul w z)) =
      S.mul w (S.rest h z) :=
  S.rest_naturality S h _ (fun z => S.act (.mulSum D h) (S.mul w z)) (S.mul w) (S.mul w)
    (by intros; rw [mul_inf_right, act_inf]) (S.act_mulSum h w) z

variable (k : B.Same D)

theorem proj_prepend (x : S A) (z : S k.sum) :
    S.proj (h.sumLeft k)
        (S.act (Row.Iso.sumAssoc h k).symm (S.sum (h.sumRight k) x z)) =
    S.sum h x (S.proj k z) := by
  refine S.proj_naturality S k _
    (fun z => S.act (Row.Iso.sumAssoc h k).symm (S.sum (h.sumRight k) x z)) (S.sum h x)
    id ?_ ?_ z
  · intro z w; rw [← act_sup, ← sum_sup, sup_idem]
  · intro y d; rw [← act_sumAssoc, act_symm_act]; rfl

theorem rest_prepend (x : S A) (z : S k.sum) :
    S.rest (h.sumLeft k)
        (S.act (Row.Iso.sumAssoc h k).symm (S.sum (h.sumRight k) x z)) =
    S.rest k z := by
  refine S.rest_naturality S k _
    (fun z => S.act (Row.Iso.sumAssoc h k).symm (S.sum (h.sumRight k) x z)) (S.sum h x)
    id ?_ ?_ z
  · intro z w; rw [← act_inf, ← sum_inf, inf_idem]
  · intro y d; rw [← act_sumAssoc, act_symm_act]; rfl

theorem proj_append (z : S h.sum) (d : S D) :
    S.proj (h.sumRight k) (S.act (.sumAssoc h k) (S.sum (h.sumLeft k) z d)) =
    S.proj h z := by
  refine S.proj_naturality S h _
    (fun z => S.act (.sumAssoc h k) (S.sum (h.sumLeft k) z d))
    id (fun y => S.sum k y d) ?_ (fun _ _ => S.act_sumAssoc ..) z
  intro z w; rw [← act_sup, ← sum_sup, sup_idem]

theorem rest_append (z : S h.sum) (d : S D) :
    S.rest (h.sumRight k) (S.act (.sumAssoc h k) (S.sum (h.sumLeft k) z d)) =
    S.sum k (S.rest h z) d := by
  refine S.rest_naturality S h _
    (fun z => S.act (.sumAssoc h k) (S.sum (h.sumLeft k) z d))
    id (fun y => S.sum k y d) ?_ (fun _ _ => S.act_sumAssoc ..) z
  intro z w; rw [← act_inf, ← sum_inf, inf_idem]

end

theorem stable_act_left_iff (h : B.Same D) (e : A.Iso B) {x f y} :
    S.Stable h (S.act e x) f y ↔ S.Stable (e.same.trans h) x (e.hom ≫ₐ f) y := by
  rw [← S.stable_act_iff (e.same.trans h) x y e (.refl D) (g := f) (by simp), act_refl]

theorem stable_act_right_iff (h : A.Same D) (e : B.Iso D) {x f y} :
    S.Stable h x f (S.act e y) ↔ S.Stable (h.trans e.same.symm) x (f ≫ₐ e.inv) y := by
  rw [← S.stable_post_iso h _ _ _ e.symm, act_symm_act]; rfl

section

variable (h : A.Same B) (k : B.Same D)

theorem proj_proj (z : S (h.sumLeft k).sum) :
    S.proj h (S.proj (h.sumLeft k) z) =
    S.proj (h.sumRight k) (S.act (.sumAssoc h k) z) := by
  refine eq_of_forall_ge_iff fun x => ?_
  rw [proj_le, stable_from_proj, proj_le, stable_act_left_iff]
  simp [Row.Iso.sumAssoc, bip.assoc]

theorem rest_rest (z : S (h.sumRight k).sum) :
    S.rest k (S.rest (h.sumRight k) z) =
    S.rest (h.sumLeft k) (S.act (Row.Iso.sumAssoc h k).symm z) := by
  refine eq_of_forall_le_iff fun y => ?_
  rw [le_rest, stable_to_rest, le_rest, stable_act_right_iff]
  rw [show bip.inr ≫ₐ (Row.Iso.sumAssoc h k).symm.inv = bip.inr ≫ₐ bip.inr by
    apply bip.ext_in
    · simp [Row.Iso.sumAssoc, bip.assoc]
    apply bip.ext_in <;> simp [Row.Iso.sumAssoc, bip.assoc]]

/-- Interchange for grading the middle of three. Wrappers with either association. -/
theorem proj_rest (z : S (h.sumRight k).sum) :
    S.proj k (S.rest (h.sumRight k) z) =
    S.rest h (S.proj (h.sumLeft k) (S.act (Row.Iso.sumAssoc h k).symm z)) := by
  apply eq_of_le_of_rk_ge
  · rw [proj_le, stable_to_rest]
    have hw := ((S.stable_rest _ z).seq (S.stable_act _ (Row.Iso.sumAssoc h k).symm)).seq
      (S.stable_proj (h.sumLeft k) _)
    have hh : (bip.inr ≫ₐ (Row.Iso.sumAssoc h k).symm.hom) ≫ₐ bip.fst = bip.fst ≫ₐ bip.inr := by
      apply bip.ext_in <;> simp [Row.Iso.sumAssoc, bip.assoc]
    erw [hh] at hw
    exact hw
  · have h₁ := S.rk_grading (h.sumRight k) z
    have h₂ := S.rk_grading (h.sumLeft k) (S.act (Row.Iso.sumAssoc h k).symm z)
    have h₃ := S.rk_grading h
      (S.proj (h.sumLeft k) (S.act (Row.Iso.sumAssoc h k).symm z))
    have h₄ := S.rk_grading k (S.rest (h.sumRight k) z)
    rw [rk_act, (Row.Iso.sumAssoc h k).dim_eq] at h₂
    rw [S.proj_proj h k, act_act_symm] at h₃
    rw [S.rest_rest h k] at h₄
    exact (mul_le_mul_iff_right₀ B.dim_pos).mp (by linarith)

theorem rest_proj (z : S (h.sumLeft k).sum) :
    S.rest h (S.proj (h.sumLeft k) z) =
    S.proj k (S.rest (h.sumRight k) (S.act (.sumAssoc h k) z)) := by
  rw [S.proj_rest h k, act_symm_act]

end

variable (h : A.Same B)

theorem proj_swap_le {z : S h.sum} {y} :
    S.proj h.symm (S.act (.sumComm h) z) ≤ y ↔ S.Stable h.right.symm z bip.snd y := by
  rw [proj_le, stable_act_left_iff]
  simp [Row.Iso.sumComm, bip.swap]

theorem le_rest_swap {z : S h.sum} {x} :
    x ≤ S.rest h.symm (S.act (.sumComm h) z) ↔ S.Stable h.left x bip.inl z := by
  rw [le_rest, stable_act_right_iff]
  rw [show bip.inr ≫ₐ (Row.Iso.sumComm h).inv = bip.inl by
    apply bip.ext_in <;> simp [Row.Iso.sumComm, bip.swap]]

theorem proj_shear (f : Mor A.obj B.obj) (z : S h.sum) :
    S.proj h (S.act (.shear h f) z) = S.proj h z := by
  refine eq_of_forall_ge_iff fun x => ?_
  rw [proj_le, proj_le, stable_act_left_iff]
  simp [Row.Iso.shear]

theorem rest_shear (f : Mor A.obj B.obj) (z : S h.sum) :
    S.rest h (S.act (.shear h f) z) = S.rest h z := by
  refine eq_of_forall_le_iff fun y => ?_
  rw [le_rest, le_rest, stable_act_right_iff]
  change S.Stable _ y (bip.inr ≫ₐ (bip.shear f).symm.hom) z ↔ _
  erw [← bip.shear_neg, bip.inr_shear_hom]

theorem proj_swap_shear_sum (x y : S A) :
    S.proj .rfl (S.act (.sumComm .rfl)
      (S.act (.shear .rfl (aid _)) (S.sum .rfl x y))) = x ⊔ y := by
  refine eq_of_forall_ge_iff fun w => ?_
  rw [S.proj_swap_le .rfl, stable_act_left_iff, stable_from_sum]
  simp [Row.Iso.shear, Mor.seq_add]

theorem rest_swap_shear_sum (x y : S A) :
    S.rest .rfl (S.act (.sumComm .rfl)
      (S.act (.shear .rfl (aid _)) (S.sum .rfl x y))) = x ⊓ y := by
  refine eq_of_forall_le_iff fun w => ?_
  rw [S.le_rest_swap .rfl, stable_act_right_iff, stable_to_sum]
  simp [Row.Iso.shear, bip.shear, Mor.seq_add, stable_neg_iff]

theorem fixed_shear_iff (z : S h.sum) (f : Mor A.obj B.obj) :
    S.act (.shear h f) z = z ↔ S.Stable h (S.proj h z) f (S.rest h z) := by
  rw [stable_from_proj, stable_to_rest]
  have he : (Row.Iso.shear h f).hom = aid h.sum.obj + (bip.fst ≫ₐ f) ≫ₐ bip.inr := by
    apply bip.ext_in <;> simp [Row.Iso.shear, Mor.add_seq]
  rw [show S.act (.shear h f) z = z ↔ S.act (.shear h f) z ≤ z from
    ⟨Eq.le, fun h => eq_of_le_of_rk_ge h (by simp)⟩, ← stable_iso, he]
  refine ⟨fun h₁ => ?_, (S.stable_aid_refl z).add⟩
  simpa using h₁.sub (S.stable_aid_refl z)

theorem sum_of_shear_of_swap (z : S (Row.Same.refl A).sum)
    (hs : S.act (.shear .rfl (aid _)) z = z)
    (hw : S.act (.sumComm .rfl) z = z) :
    z = S.sum .rfl (S.proj .rfl z) (S.proj .rfl z) := by
  rw [fixed_shear_iff, stable_aid] at hs
  apply le_antisymm
  · rw [le_sum, ← S.proj_swap_le .rfl, hw]
    exact ⟨S.stable_proj .., le_rfl⟩
  · rw [sum_le, ← S.le_rest_swap .rfl, hw, ← le_rest]
    exact ⟨hs, hs⟩

end OAI.NumberTheory.Langlands.LMS
