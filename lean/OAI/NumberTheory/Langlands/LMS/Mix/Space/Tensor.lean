module

public import OAI.NumberTheory.Langlands.LMS.Mix.Space.Pure
import OAI.NumberTheory.Langlands.LMSStable
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensor operation

Characterize via testing both incoming and outgoing arrows against pure points.
Existence via induction by separable sums. Functoriality and uniqueness via
factoring arrows into sums of paths through pure points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

namespace Space

omit [Rows C] [Rows.Mixable C] in
theorem tm_zero_left {T : C} (h : Mor Y Z) : (0 : Mor X T) ⊗ₐ h = 0 := by
  simpa using add_tMap (0 : Mor X T) 0 h

omit [Rows C] [Rows.Mixable C] in
theorem tm_zero_right {T : C} (h : Mor Y Z) : h ⊗ₐ (0 : Mor X T) = 0 := by
  simpa using tMap_add h (0 : Mor X T) 0

attribute [local simp] tm_zero_left tm_zero_right

omit [Rows C] [Rows.Mixable C] in
theorem tm_right {U V : C} (f : Mor X Y) (k : Mor Y Z) (h : Mor U V) :
    f ⊗ₐ h ≫ₐ (tRight V).map k = (f ≫ₐ k) ⊗ₐ h := by
  simpa using! (tMap_seq f k h (aid V)).symm

omit [Rows C] [Rows.Mixable C] in
theorem right_tm {U V : C} (f : Mor X Y) (k : Mor Y Z) (h : Mor U V) :
    (tRight U).map f ≫ₐ k ⊗ₐ h = (f ≫ₐ k) ⊗ₐ h := by
  simpa using! (tMap_seq f k (aid U) h).symm

structure Product (x : Space S X) (y : Space S Y) (z : Space S (X ⊗ₒ Y)) : Prop where
  pre {A B : Row C} {a : S A} {b : S B} {f h} :
    Arr (put S A a) f x → Arr (put S B b) h y →
    Arr (put S (A * B) (S.mul a b)) (f ⊗ₐ h) z
  post {A B : Row C} {a : S A} {b : S B} {f h} :
    Arr x f (put S A a) → Arr y h (put S B b) →
    Arr z (f ⊗ₐ h) (put S (A * B) (S.mul a b))

namespace Product

variable {U V : C} {x : Space S X} {y : Space S Y} {z : Space S (X ⊗ₒ Y)}

theorem lift (p : Product x y z) {x' : Space S U} {y' : Space S V} {z'}
    (q : Product x' y' z') {f h} (hf : Arr x f x') (hh : Arr y h y') :
    Arr z (f ⊗ₐ h) z' := by
  refine hf.paths (fun f => Arr z (f ⊗ₐ h) z') (by simp [arr_zero])
    (fun _ _ a b => by rw [add_tMap]; exact a.add b)
    (fun _ _ u v hu hv => ?_)
  refine hh.paths (fun h => Arr z ((u ≫ₐ v) ⊗ₐ h) z') (by simp [arr_zero])
    (fun _ _ a b => by rw [tMap_add]; exact a.add b)
    (fun _ _ _ _ ha hb => ?_)
  rw [tMap_seq]
  exact (p.post hu ha).seq (q.pre hv hb)

theorem le (p : Product x y z) {z'} (q : Product x y z') : z ≤ z' := by
  simpa [tMap_aid] using p.lift q (arr_id.mpr le_rfl) (arr_id.mpr le_rfl)

theorem unique (p : Product x y z) {z'} (q : Product x y z') : z = z' :=
  (p.le q).antisymm (q.le p)

private theorem put_lift {E : Row C} {a : S A} {b : S B} {u : S D} {v : S E}
    {f h} (hf : Arr (put S A a) f (put S D u)) (hh : Arr (put S B b) h (put S E v)) :
    Arr (put S (A * B) (S.mul a b)) (f ⊗ₐ h) (put S (D * E) (S.mul u v)) := by
  by_cases ha : A.Same D
  · by_cases hb : B.Same E
    · rw [put_arr (ha.mul hb)]
      exact ((put_arr ha).mp hf).tensor ((put_arr hb).mp hh)
    · simp [Rows.Mixable.orthog hb h, arr_zero]
  · simp [Rows.Mixable.orthog ha f, arr_zero]

theorem of_put (a : S A) (b : S B) :
    Product (put S A a) (put S B b) (put S (A * B) (S.mul a b)) :=
  ⟨put_lift, put_lift⟩

theorem null (h : IsZeroA X) (x : Space S X) (y : Space S Y) :
    Product x y 0 where
  pre {_ _ _ _ f} _ _ := by simp [h.eq_to f, arr_zero]
  post {_ _ _ _ f} _ _ := by simp [h.eq_from f, arr_zero]

theorem transport (p : Product x y z) (e : IsoA X U) (i : IsoA Y V) :
    Product (tr e x) (tr i y) (tr (e.tensor i) z) where
  pre hf hh := by
    rw [arr_to_tr] at hf hh
    rw [arr_to_tr, IsoA.tensor_inv, ← tMap_seq]
    exact p.pre hf hh
  post hf hh := by
    rw [arr_from_tr] at hf hh
    rw [arr_from_tr, IsoA.tensor_hom, ← tMap_seq]
    exact p.post hf hh

private theorem put_swap (a : S A) (b : S B) :
    put S (A * B) (S.mul a b) =
      tr (tBraid B.obj A.obj) (put S (B * A) (S.mul b a)) :=
  (congrArg (put S _) (S.act_mulComm b a).symm).trans (put_act ..)

theorem swap (p : Product x y z) : Product y x (tr (tBraid X Y) z) where
  pre hf hh := by
    rw [put_swap, arr_to_tr, tBraid_inv_nat, arr_from_tr, IsoA.hom_inv_seq]
    exact p.pre hh hf
  post hf hh := by
    rw [put_swap, arr_to_tr, tBraid_inv_nat, arr_from_tr, IsoA.hom_inv_seq]
    exact p.post hh hf

theorem sum (p : Product x y z) {x' : Space S U} {z'} (q : Product x' y z') :
    Product (pair x x') y (tr (addMul X U Y).symm (pair z z')) where
  pre hf hh := by
    rw [arr_to_pair] at hf
    rw [arr_to_tr, arr_to_pair, Mor.seq_assoc, Mor.seq_assoc _ _ bip.snd]
    simp only [IsoA.symm_inv, addMul, AF.bipIso_hom_fst, AF.bipIso_hom_snd, tm_right]
    exact ⟨p.pre hf.1 hh, q.pre hf.2 hh⟩
  post hf hh := by
    rw [arr_from_pair] at hf
    rw [arr_from_tr, arr_from_pair]
    erw [IsoA.symm_hom, addMul, (tRight Y).bipIso_inl_inv_seq X U,
      (tRight Y).bipIso_inr_inv_seq X U, right_tm, right_tm]
    exact ⟨p.post hf.1 hh, q.post hf.2 hh⟩

theorem some_left (y : Space S Y)
    (h : ∀ (A : Row C) (a : S A), ∃ z, Product (put S A a) y z) (x : Space S X) :
    ∃ z, Product x y z := by
  induction X using inductWrite with
  | zero _ hx => exact ⟨_, null hx ..⟩
  | row A =>
    obtain ⟨_, rfl⟩ := (put S A).surjective x
    exact h _ _
  | add _ _ k hx hu =>
    obtain ⟨a, b, rfl⟩ := pair_sep k x
    obtain ⟨_, p⟩ := hx a
    obtain ⟨_, q⟩ := hu b
    exact ⟨_, p.sum q⟩
  | iso _ _ e ih =>
    obtain ⟨a, rfl⟩ := tr_surjective e x
    obtain ⟨_, p⟩ := ih a
    have k := p.transport e (.refl Y)
    rw [tr_refl] at k
    exact ⟨_, k⟩

theorem some (x : Space S X) (y : Space S Y) : ∃ z, Product x y z := by
  refine some_left y (fun A a => ?_) x
  obtain ⟨_, p⟩ := some_left (put S A a) (fun _ _ => ⟨_, of_put ..⟩) y
  exact ⟨_, p.swap⟩

end Product

def mul (x : Space S X) (y : Space S Y) : Space S (X ⊗ₒ Y) :=
  (Product.some x y).choose

variable {U V : C} (x : Space S X) (y : Space S Y)

theorem product : Product x y (mul x y) := (Product.some x y).choose_spec

theorem put_mul (a : S A) (b : S B) :
    put S (A * B) (S.mul a b) = mul (put S A a) (put S B b) :=
  (Product.of_put a b).unique (product ..)

theorem mul_braid : tr (tBraid X Y) (mul x y) = mul y x :=
  (product ..).swap.unique (product ..)

theorem tr_mul (e : IsoA X U) (i : IsoA Y V) :
    tr (e.tensor i) (mul x y) = mul (tr e x) (tr i y) :=
  ((product ..).transport ..).unique (product ..)

theorem Arr.tensor {x : Space S X} {y : Space S Y} {u : Space S U} {v : Space S V} {f h}
    (hf : Arr x f u) (hh : Arr y h v) : Arr (mul x y) (f ⊗ₐ h) (mul u v) :=
  (product ..).lift (product ..) hf hh

theorem pair_mul (u : Space S U) :
    tr (addMul X U Y) (mul (pair x u) y) = pair (mul x y) (mul u y) := by
  rw [(product ..).unique ((product x y).sum (product u y)), tr_tr_symm]

theorem mul_pair (u : Space S U) :
    tr (mulAdd X Y U) (mul x (pair y u)) = pair (mul x y) (mul x u) := by
  have h : Arr x (aid X) x := arr_id.mpr le_rfl
  apply eq_pair
  · erw [arr_from_tr, mulAdd, (tLeft X).bipIso_hom_fst Y U]
    exact h.tensor (pair_fst ..)
  · erw [arr_from_tr, mulAdd, (tLeft X).bipIso_hom_snd Y U]
    exact h.tensor (pair_snd ..)
  · erw [arr_to_tr, mulAdd, (tLeft X).bipIso_inl_inv Y U]
    exact h.tensor (pair_inl ..)
  · erw [arr_to_tr, mulAdd, (tLeft X).bipIso_inr_inv Y U]
    exact h.tensor (pair_inr ..)

end Space
end OAI.NumberTheory.Langlands.LMS.Mix
