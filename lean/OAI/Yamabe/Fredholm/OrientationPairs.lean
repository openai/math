module

public import OAI.Yamabe.Fredholm.DeterminantOrientation

namespace OAI

/-! Basic formulas in kernel/cokernel presentations. -/

open Module

namespace Yamabe.Fredholm

public section

lemma SignEquiv.sdiv_both {A B : Type*} [Torsor ℤˣ A] [Torsor ℤˣ B]
    (f g : A →ₛ B) (a a' : A) :
    f a /ₛ g a' = (f /ₛ g) * (a /ₛ a') := by
  rw [← sdiv_mul_sdiv_cancel _ (g a), apply_sdiv, sdiv_apply]

lemma SignEquiv.sdiv_pair {A B C : Type*} [Torsor ℤˣ A] [Torsor ℤˣ B] [Torsor ℤˣ C]
    (f : A →ₛ B →ₛ C) (a a' : A) (b b' : B) :
    f a b /ₛ f a' b' = (a /ₛ a') * (b /ₛ b') := by
  rw [sdiv_both, sdiv_apply]

lemma sdiv_smul_smul {A : Type*} [Torsor ℤˣ A] (s : ℤˣ) (a b : A) :
    (s • a) /ₛ (s • b) = a /ₛ b := by
  rw [sdiv_smul_eq_sdiv_div, smul_sdiv_assoc, mul_comm, mul_div_cancel_right]

namespace DetOrientation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (L : E →L[ℝ] F) (L' : E' →L[ℝ] F')

@[elab_as_elim]
theorem induction {P : DetOrientation L → Prop} (o : DetOrientation L)
    (pair : ∀ k q, P (DetOrientation.pair L k q)) : P o := by
  obtain ⟨_, rfl⟩ := (DetOrientation.pair L (LinearOrientation.pos _)).surjective o
  exact pair ..

@[simp]
theorem pair_pos : pair L (LinearOrientation.pos _) (LinearOrientation.pos _) = plus L := by rw [plus]

@[simp]
theorem kernelOrientation_plus : kernelOrientation L
    (plus L) = LinearOrientation.pos _ := by rw [kernelOrientation, SignEquiv.pair_self]

@[simp]
theorem kernelOrientation_pair (k : LinearOrientation L.ker) : kernelOrientation L
    (pair L k (LinearOrientation.pos _)) = k := by
  rw [← sdiv_eq_one_iff_eq, ← sdiv_mul_sdiv_cancel _ (kernelOrientation L (plus L)),
    SignEquiv.sdiv_apply, kernelOrientation_plus, ← pair_pos, SignEquiv.apply_sdiv, SignEquiv.sdiv_apply,
    sdiv_mul_sdiv_cancel, sdiv_self]

theorem kernelOrientation_symm (k : LinearOrientation L.ker) :
    (kernelOrientation L).symm k = pair L k (LinearOrientation.pos _) := by
  rw [SignEquiv.symm_apply_eq, kernelOrientation_pair]

theorem map_pair (p : E →L[ℝ] E') (q : F →L[ℝ] F')
    (k : LinearOrientation L.ker) (c : LinearOrientation (F ⧸ L.range)) :
    map L L' p q (pair L k c) =
      pair L'
        (LinearOrientation.fmap (L.kerMap L' p).toLinearMap k)
        (LinearOrientation.fmap (L.cokMap L' q).toLinearMap c) := by
  rw [map, SignEquiv.pair_apply, eq_comm, eq_smul_iff_sdiv_eq, ← pair_pos,
    SignEquiv.sdiv_pair, SignEquiv.sdiv_pair, SignEquiv.sdiv_apply, SignEquiv.sdiv_apply]

theorem prod_pair (k : LinearOrientation L.ker) (c : LinearOrientation (F ⧸ L.range))
    (k' : LinearOrientation L'.ker) (c' : LinearOrientation (F' ⧸ L'.range)) :
    prod L L' (pair L k c) (pair L' k' c') =
      ((-1 : ℤˣ) ^ ((finrank ℝ (F ⧸ L.range) : ℤ) * L'.index)) •
        pair (L.prodMap L')
          (LinearOrientation.map (L.kerProdEquiv L') (LinearOrientation.prod k k'))
          (LinearOrientation.map (L.cokProdEquiv L') (LinearOrientation.prod c c')) := by
  rw [prod, SignEquiv.pair_apply, SignEquiv.smul_apply, SignEquiv.pair_apply, ← mul_smul,
    eq_comm, eq_smul_iff_sdiv_eq, sdiv_smul_smul, ← pair_pos L, ← pair_pos L']
  simp only [SignEquiv.sdiv_pair, SignEquiv.sdiv_apply]
  ac_rfl

private theorem sign_dup (k u d q : ℤˣ) :
    (k * u) * q = (k * (d * q)) * (u * d) := by
  rw [show (k * (d * q)) * (u * d) = ((k * u) * q) * (d * d) by ac_rfl,
    show d * d = 1 by rw [← inv_mul_cancel d, sign_inv_self],
    mul_one]

theorem ColumnSplitting.augment_pair {L : E →L[ℝ] F} {C : V →L[ℝ] F}
    {U D : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup D] [Module ℝ D]
    (s : ColumnSplitting L C U D)
    (k : LinearOrientation L.ker) (u : LinearOrientation U) (d : LinearOrientation D) (q : LinearOrientation (F ⧸ (L.coprod C).range)) :
    s.augment (pair L k (LinearOrientation.map s.cokernelEquiv (LinearOrientation.prod d q))) (LinearOrientation.map s.columnEquiv (LinearOrientation.prod u d)) =
      ((-1 : ℤˣ) ^ (finrank ℝ (F ⧸ L.range) * finrank ℝ U)) •
        pair (L.coprod C) (LinearOrientation.map s.kernelEquiv (LinearOrientation.prod k u)) q := by
  rw [ColumnSplitting.augment, SignEquiv.pair_apply, SignEquiv.smul_apply, SignEquiv.pair_apply, ← mul_smul,
    eq_comm, eq_smul_iff_sdiv_eq, sdiv_smul_smul]
  simp only [SignEquiv.sdiv_pair, SignEquiv.sdiv_apply]
  exact sign_dup ..

@[simp]
theorem cast_rfl (o : DetOrientation L) : cast rfl o = o := rfl

theorem cast_trans {L M N : E →L[ℝ] F}
    (h : L = M) (h' : M = N) (o : DetOrientation L) :
    cast h' (cast h o) = cast (h.trans h') o := by
  subst h; subst h'; rfl

theorem cast_symm {L M : E →L[ℝ] F} (h : L = M) :
    (cast h).symm = cast h.symm := by
  subst h
  ext
  simp only [SignEquiv.symm_apply_eq, cast_rfl]

end DetOrientation
end
end Yamabe.Fredholm

end OAI
