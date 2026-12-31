module

public import OAI.NumberTheory.Langlands.LMS.Mix.Space.Tensor

/-!
# Tensor and lattice structure

Binary induction by separable sums reduces compatibility to pure rows.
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

theorem binary (P : C → C → Prop)
    (row : ∀ A B : Row C, P A.obj B.obj)
    (null : ∀ X Y, (IsZeroA X ∨ IsZeroA Y) → IsZeroA (X ⊗ₒ Y) → P X Y)
    (left : ∀ X Z Y, Sep X Z → P X Y → P Z Y → P (bip X Z) Y)
    (right : ∀ X Y Z, Sep Y Z → P X Y → P X Z → P X (bip Y Z))
    (iso : ∀ {X Y U V}, IsoA X U → IsoA Y V → P X Y → P U V)
    (X Y : C) : P X Y := by
  induction X using inductWrite with
  | zero _ h => exact null _ _ (.inl h) ((tRight _).map_isZero h)
  | row =>
    induction Y using inductWrite with
    | zero _ h => exact null _ _ (.inr h) ((tLeft _).map_isZero h)
    | row => exact row ..
    | add _ _ k h i => exact right _ _ _ k h i
    | iso _ _ e h => exact iso (.refl _) e h
  | add _ _ k h i => exact left _ _ _ k h i
  | iso _ _ e h => exact iso e (.refl _) h

theorem tr_injective (e : IsoA X Y) : Function.Injective (tr e : Space S X → _) :=
  Function.LeftInverse.injective (fun x => tr_symm_tr x e)

theorem rk_null (h : IsZeroA X) (x : Space S X) : rk x = 0 := by
  rw [(sub h).elim x 0, rk_zero]

theorem rk_mul (x : Space S X) (y : Space S Y) :
    rk (mul x y) = rk x * mass Y + mass X * rk y := by
  refine binary (fun U V => ∀ (x : Space S U) (y : Space S V),
    rk (mul x y) = rk x * mass V + mass U * rk y) ?_ ?_ ?_ ?_ ?_ X Y x y
  · intro A B x y
    obtain ⟨_, rfl⟩ := (put S A).surjective x
    obtain ⟨_, rfl⟩ := (put S B).surjective y
    rw [← put_mul, rk_put, rk_put, rk_put, mass_row, mass_row, S.rk_mul, Row.dim_mul]
    ring
  · rintro _ _ (h | h) k x y <;> rw [rk_null k, mass_zero h, rk_null h] <;> ring
  · intro _ _ _ k h i x y
    obtain ⟨_, _, rfl⟩ := pair_sep k x
    rw [← rk_tr (addMul ..), pair_mul, rk_pair, h, i, rk_pair, mass_bip]
    ring
  · intro _ _ _ k h i x y
    obtain ⟨_, _, rfl⟩ := pair_sep k y
    rw [← rk_tr (mulAdd ..), mul_pair, rk_pair, h, i, rk_pair, mass_bip]
    ring
  · intro _ _ _ _ e i h x y
    obtain ⟨_, rfl⟩ := tr_surjective e x
    obtain ⟨_, rfl⟩ := tr_surjective i y
    rw [← tr_mul, rk_tr, h, rk_tr, rk_tr, mass_iso e, mass_iso i]

@[simp] theorem mul_zero :
    mul (0 : Space S X) (0 : Space S Y) = 0 := by
  refine binary (fun U V => mul (0 : Space S U) (0 : Space S V) = 0) ?_ ?_ ?_ ?_ ?_ X Y
  · intro A B; rw [← put_zero, ← put_zero (A := B), ← put_mul, S.mul_zero_zero, put_zero]
  · exact fun _ _ _ k => (sub k).elim ..
  · intro _ _ _ _ h i
    apply tr_injective (addMul ..)
    rw [← pair_zero, pair_mul, h, i, pair_zero, tr_zero]
  · intro _ _ _ _ h i
    apply tr_injective (mulAdd ..)
    rw [← pair_zero, mul_pair, h, i, pair_zero, tr_zero]
  · intro _ _ _ _ e i h
    rw [← tr_zero e, ← tr_zero i, ← tr_mul, h, tr_zero]

theorem shift_sup_mul (x x' : Space S X) (y : Space S Y) (t : ℝ) :
    mul (shift (x ⊔ x') t) y = shift (mul x y ⊔ mul x' y) t := by
  refine binary (fun U V => ∀ (x x' : Space S U) (y : Space S V),
    mul (shift (x ⊔ x') t) y = shift (mul x y ⊔ mul x' y) t) ?_ ?_ ?_ ?_ ?_ X Y x x' y
  · intro A B x x' y
    obtain ⟨_, rfl⟩ := (put S A).surjective x
    obtain ⟨_, rfl⟩ := (put S A).surjective x'
    obtain ⟨_, rfl⟩ := (put S B).surjective y
    rw [← map_sup, ← put_shift, ← put_mul, S.shift_mul, S.mul_sup_left,
      put_shift, map_sup, put_mul, put_mul]
  · exact fun _ _ _ k _ _ _ => (sub k).elim ..
  · intro _ _ _ k h i x x' y
    obtain ⟨_, _, rfl⟩ := pair_sep k x
    obtain ⟨_, _, rfl⟩ := pair_sep k x'
    apply tr_injective (addMul ..)
    rw [← pair_sup, ← pair_shift, pair_mul, h, i, tr_shift, tr_sup, pair_mul, pair_mul,
      pair_shift, pair_sup]
  · intro _ _ _ k h i x x' y
    obtain ⟨_, _, rfl⟩ := pair_sep k y
    apply tr_injective (mulAdd ..)
    rw [mul_pair, h, i, tr_shift, tr_sup, mul_pair, mul_pair, pair_shift, pair_sup]
  · intro _ _ _ _ e i h x x' y
    obtain ⟨_, rfl⟩ := tr_surjective e x
    obtain ⟨_, rfl⟩ := tr_surjective e x'
    obtain ⟨_, rfl⟩ := tr_surjective i y
    rw [← tr_sup, ← tr_shift, ← tr_mul, h, tr_shift, tr_sup, tr_mul, tr_mul]

theorem shift_mul (x : Space S X) (y : Space S Y) (t : ℝ) :
    mul (shift x t) y = shift (mul x y) t := by
  simpa using shift_sup_mul x x y t

theorem sup_mul (x x' : Space S X) (y : Space S Y) :
    mul (x ⊔ x') y = mul x y ⊔ mul x' y := by
  simpa using shift_sup_mul x x' y 0

private theorem tr_eq_by_rk {e : IsoA X Y} {x : Space S X} {y : Space S Y}
    (he : rk x = rk y) (h : Arr x e.hom y) : tr e x = y := by
  have hle : tr e x ≤ y := by simpa using (tr_inv e x).seq h
  by_contra k
  exact (rk_strictMono (lt_of_le_of_ne hle k)).ne ((rk_tr ..).trans he)

private theorem arr_of_tr {e : IsoA X Y} {x : Space S X} {y : Space S Y}
    (h : y = tr e x) : Arr x e.hom y :=
  h.symm ▸ tr_hom e x

theorem one_mul (x : Space S X) : tr (tLUnit X) (mul 0 x) = x := by
  have m : mass (tUnit C) = 1 := (mass_row (1 : Row C)).trans Row.dim_one
  apply tr_eq_by_rk (by simp [rk_mul, rk_zero, m])
  rw [← Mor.seq_aid (tLUnit X).hom]
  refine (arr_id.mpr (le_refl x)).paths (fun f => Arr (mul 0 x) ((tLUnit X).hom ≫ₐ f) x)
    (by simp [arr_zero]) (fun _ _ h k => by rw [Mor.seq_add]; exact h.add k)
    (fun A a f g hf hg => ?_)
  have p : Arr (mul 0 (put S A a)) (tLUnit _).hom (put S A a) := by
    have h := put_act (S.mul 0 a) (.oneMul A)
    rw [S.act_oneMul, put_mul, put_zero] at h
    exact arr_of_tr h
  rw [← Mor.seq_assoc, ← tLUnit_nat]
  exact (((arr_orig _).tensor hf).seq p).seq hg

theorem mul_one (x : Space S X) : tr (tRUnit X) (mul x 0) = x := by
  have m : mass (tUnit C) = 1 := (mass_row (1 : Row C)).trans Row.dim_one
  apply tr_eq_by_rk (by simp [rk_mul, rk_zero, m])
  rw [← Mor.seq_aid (tRUnit X).hom]
  refine (arr_id.mpr (le_refl x)).paths (fun f => Arr (mul x 0) ((tRUnit X).hom ≫ₐ f) x)
    (by simp [arr_zero]) (fun _ _ h k => by rw [Mor.seq_add]; exact h.add k)
    (fun A a f g hf hg => ?_)
  have p : Arr (mul (put S A a) 0) (tRUnit _).hom (put S A a) := by
    have h := put_act (S.mul a 0) (.mulOne A)
    rw [S.act_mulOne, put_mul, put_zero] at h
    exact arr_of_tr h
  rw [← Mor.seq_assoc, ← tRUnit_nat]
  exact ((hf.tensor (arr_orig _)).seq p).seq hg

attribute [local simp] tm_zero_left tm_zero_right

theorem assoc (x : Space S X) (y : Space S Y) (z : Space S Z) :
    tr (tAssoc X Y Z) (mul (mul x y) z) = mul x (mul y z) := by
  apply tr_eq_by_rk (by simp only [rk_mul, mass_tensor]; ring)
  let P := fun f g h => Arr (mul (mul x y) z)
    ((tAssoc X Y Z).hom ≫ₐ f ⊗ₐ (g ⊗ₐ h)) (mul x (mul y z))
  suffices P (aid X) (aid Y) (aid Z) by simpa [P, tMap_aid]
  refine (arr_id.mpr (le_refl x)).paths (fun f => P f _ _)
    (by simp [P, arr_zero])
    (fun _ _ i j => by unfold P; rw [add_tMap, Mor.seq_add]; exact i.add j)
    (fun A a f f' hf hf' => ?_)
  refine (arr_id.mpr (le_refl y)).paths (fun g => P _ g _)
    (by simp [P, arr_zero])
    (fun _ _ i j => by unfold P; rw [add_tMap, tMap_add, Mor.seq_add]; exact i.add j)
    (fun B b g g' hg hg' => ?_)
  refine (arr_id.mpr (le_refl z)).paths (fun h => P _ _ h)
    (by simp [P, arr_zero])
    (fun _ _ i j => by unfold P; rw [tMap_add, tMap_add, Mor.seq_add]; exact i.add j)
    (fun D d h h' hh hh' => ?_)
  unfold P
  rw [tMap_seq g, tMap_seq f, ← Mor.seq_assoc, ← tAssoc_nat]
  have he := put_act (S.mul (S.mul a b) d) (.mulAssoc ..)
  simp only [S.act_mulAssoc, put_mul] at he
  exact (((hf.tensor hg).tensor hh).seq (arr_of_tr he)).seq (hf'.tensor (hg'.tensor hh'))

end Space
end OAI.NumberTheory.Langlands.LMS.Mix
