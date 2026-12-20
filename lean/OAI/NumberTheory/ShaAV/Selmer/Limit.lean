module

public import OAI.NumberTheory.ShaAV.Selmer.Prufer

/-!
# The tensor product with ℚ_p/ℤ_p as a direct limit

We show that given compatible maps M/p^i M → S (expressed in terms of maps
on M), one has a unique map ℚ_p/ℤ_p ⊗ M → S sending each p^(-i) ⊗ m to the
image of m at level i. Moreover every tensor is of the form p^(-i) ⊗ m.
-/

public section

noncomputable section

namespace SAV.Selmer

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]
variable {M T S : Type} [AddCommGroup M] [AddCommGroup T] [AddCommGroup S]

/-- A compatible sequence of points killed by p powers induces a map from ℚ_p/ℤ_p. -/
theorem exists_basic_hom (t : ℕ → T)
    (hzero : ∀ i, p ^ i • t i = 0)
    (hcompat : ∀ i j : ℕ, i ≤ j → p ^ (j - i) • t j = t i) :
    ∃ f : QpZp p →+ T, ∀ i, f (basic p i) = t i := by
  let r (d : QpZp p) (x : T) : Prop := ∃ (i : ℕ) (a : ℤ), a • basic p i = d ∧ a • t i = x
  have sub {d e x y} : r d x → r e y → r (d - e) (x - y) := by
    rintro ⟨i, a, rfl, rfl⟩ ⟨j, b, rfl, rfl⟩
    exact ⟨max i j, a * ↑(p ^ (max i j - i) : ℕ) - b * ↑(p ^ (max i j - j) : ℕ),
      by rw [sub_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
        basic_compat p (le_max_left i j), basic_compat p (le_max_right i j)],
      by rw [sub_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
        hcompat _ _ (le_max_left i j), hcompat _ _ (le_max_right i j)]⟩
  have zero {x} : r 0 x → x = 0 := by
    rintro ⟨i, a, ha, rfl⟩
    obtain ⟨b, rfl⟩ := (zsmul_basic_zero i a).mp ha
    rw [mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, hzero, smul_zero]
  have ex d : ∃ x, r d x := by
    obtain ⟨i, a, rfl⟩ := basic_gen d
    exact ⟨_, i, a, rfl, rfl⟩
  choose f hf using ex
  have eq {d x} (h : r d x) : f d = x := sub_eq_zero.mp (zero (by simpa using sub (hf d) h))
  have add d e : f (d + e) = f d + f e := by
    rw [← sub_eq_iff_eq_add]
    exact (eq (by simpa using sub (hf (d + e)) (hf e))).symm
  exact ⟨⟨⟨f, zero (hf 0)⟩, add⟩, fun i => eq ⟨i, 1, one_smul _ _, one_smul _ _⟩⟩

theorem tensor_zsmul (x : T) (a : ℤ) (m : M) : x ⊗ₜ[ℤ] (a • m) = (a • x) ⊗ₜ[ℤ] m :=
  (TensorProduct.smul_tmul a x m).symm

private theorem tensor_nsmul (x : T) (n : ℕ) (m : M) : x ⊗ₜ[ℤ] (n • m) = (n • x) ⊗ₜ[ℤ] m :=
  (TensorProduct.smul_tmul n x m).symm

variable (p)

theorem tensor_basic_compat {i j : ℕ} (h : i ≤ j) (m : M) :
    basic p j ⊗ₜ[ℤ] (p ^ (j - i) • m) = basic p i ⊗ₜ[ℤ] m := by
  rw [tensor_nsmul, basic_compat p h]

theorem tensor_basic_zero (i : ℕ) (m : M) : basic p i ⊗ₜ[ℤ] (p ^ i • m) = 0 := by
  rw [tensor_nsmul, pow_smul_basic, TensorProduct.zero_tmul]

variable {p}

theorem exists_basic_tmul (x : QpZp p ⊗[ℤ] M) : ∃ i m, basic p i ⊗ₜ[ℤ] m = x := by
  induction x with
  | add x y hx hy =>
      obtain ⟨i, m, rfl⟩ := hx
      obtain ⟨j, n, rfl⟩ := hy
      rw [← tensor_basic_compat p (le_max_left i j), ← tensor_basic_compat p (le_max_right i j),
        ← TensorProduct.tmul_add]
      exact ⟨_, _, rfl⟩
  | tmul d m =>
      obtain ⟨i, a, rfl⟩ := basic_gen d
      exact ⟨i, a • m, tensor_zsmul _ _ _⟩

theorem tensor_ext {f g : QpZp p ⊗[ℤ] M →+ S}
    (h : ∀ i m, f (basic p i ⊗ₜ[ℤ] m) = g (basic p i ⊗ₜ[ℤ] m)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i, m, rfl⟩ := exists_basic_tmul x
  exact h _ _

/-- The universal mapping property for compatible maps M/p^i M → S. -/
theorem existsUnique_tensor_hom (f : ℕ → M →+ S)
    (hzero : ∀ i m, p ^ i • f i m = 0)
    (hcompat : ∀ i j : ℕ, i ≤ j → ∀ m, f j (p ^ (j - i) • m) = f i m) :
    ∃! K : QpZp p ⊗[ℤ] M →+ S, ∀ i m, K (basic p i ⊗ₜ[ℤ] m) = f i m := by
  obtain ⟨b, hb⟩ := exists_basic_hom (p := p) f
    (fun i => AddMonoidHom.ext (hzero i))
    (fun i j h => AddMonoidHom.ext (fun m => by
      rw [AddMonoidHom.smul_apply, ← map_nsmul, hcompat i j h]))
  let K : QpZp p ⊗[ℤ] M →+ S := TensorProduct.liftAddHom b (by
    intros
    rw [map_zsmul, AddMonoidHom.smul_apply, map_zsmul])
  have hK i m : K (basic p i ⊗ₜ[ℤ] m) = f i m := DFunLike.congr_fun (hb i) m
  exact ⟨K, hK, fun K' h' => tensor_ext fun i m => (h' i m).trans (hK i m).symm⟩

end SAV.Selmer
