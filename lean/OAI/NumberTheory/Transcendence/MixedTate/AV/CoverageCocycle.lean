module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Additive and multiplicative flat descent in degree one

A cocycle for one faithfully flat algebra B/R, valued in either the
additive group or (if R local) the multiplicative group, is a
coboundary.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.FF

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

abbrev l : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft

abbrev r : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight

abbrev p12 : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B := Algebra.TensorProduct.includeLeft

abbrev p13 : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B :=
  Algebra.TensorProduct.map l (.id _ _)

abbrev p23 : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B :=
  Algebra.TensorProduct.map r (.id _ _)

@[simp] lemma p12_l (x : B) : p12 (l (R := R) x) = p13 (l x) := by
  simp [p12, p13, l]

@[simp] lemma p12_r (x : B) : p12 (r (R := R) x) = p23 (l x) := by
  simp [p12, p23, r, l]

@[simp] lemma p13_r (x : B) : p13 (r (R := R) x) = p23 (r x) := by
  simp [p13, p23, r]

theorem add_coboundary [Module.FaithfullyFlat R B]
    (z : B ⊗[R] B) (h : p12 z + p23 z = p13 z) :
    ∃ b : B, z = l b - r b := by
  let d := (l (R := R) (B := B)).toLinearMap - r.toLinearMap
  suffices e : z ∈ LinearMap.range d by
    obtain ⟨b, rfl⟩ := e
    exact ⟨b, rfl⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := B) R _ _).mp
  apply (TensorProduct.comm R B _).injective
  rw [map_zero, TensorProduct.comm_tmul, ← Submodule.mkQ_apply, ← LinearMap.rTensor_tmul]
  change (LinearMap.range d).mkQ.rTensor B (p12 z) = 0
  rw [eq_sub_iff_add_eq.mpr h]
  clear h
  induction z with
  | add _ _ h k => rw [map_add, map_add, add_sub_add_comm, map_add, h, k, add_zero]
  | tmul x y =>
    rw [p13, p23, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      ← TensorProduct.sub_tmul, LinearMap.rTensor_tmul,
      show (LinearMap.range d).mkQ (l x - r x) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩, TensorProduct.zero_tmul]

lemma mul_section [Module.Flat R B] (z : B ⊗[R] B) (hz : IsUnit z)
    (h : p12 z * p23 z = p13 z) {I : Ideal B} (hi : I ≠ ⊤) :
    ∃ b ∉ I, z * r b = l b := by
  let d := (LinearMap.mulLeft R z).comp r.toLinearMap - l.toLinearMap
  have hd (t : B ⊗[R] B) :
      d.rTensor B t = p12 z * p23 t - p13 t := by
    induction t with
    | add _ _ h k => rw [map_add, h, k, map_add, map_add, mul_add, add_sub_add_comm]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, p23, p13, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, p12, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.sub_tmul]
      rfl
  have hex : Function.Exact (LinearMap.ker d).subtype d := by
    intro x
    simp
  obtain ⟨x,hx⟩ := (Module.Flat.rTensor_exact B hex z).mp (by rw [hd, h, sub_self])
  by_contra! hh
  apply hi
  apply Ideal.eq_top_of_isUnit_mem _ _ (hz.map (Algebra.TensorProduct.lmul'' R))
  rw [← hx]
  clear hx
  induction x with
  | add _ _ h k => rw [map_add, map_add]; exact I.add_mem h k
  | tmul x y =>
    have hx : x.val ∈ I := by
      by_contra hn
      exact hh _ hn (sub_eq_zero.mp x.property)
    simpa [Algebra.TensorProduct.lmul''] using I.mul_mem_right y hx

open IsLocalRing

theorem mul_coboundary [Module.FaithfullyFlat R B] [IsLocalRing R]
    (z : (B ⊗[R] B)ˣ) (h : p12 z.val * p23 z.val = p13 z.val) :
    ∃ b : Bˣ, z.val * r b.val = l b.val := by
  let m : PrimeSpectrum R := ⟨maximalIdeal R, inferInstance⟩
  obtain ⟨q,hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := R) (B := B) m
  obtain ⟨x,hx,hx'⟩ := mul_section _ z.isUnit h q.isPrime.ne_top
  have hn : p12 (z⁻¹).val * p23 (z⁻¹).val = p13 (z⁻¹).val := by
    apply (z.isUnit.map p13).mul_right_cancel
    rw [← map_mul, Units.inv_mul, map_one, ← h, mul_mul_mul_comm,
      ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, mul_one]
  obtain ⟨y,hy,hy'⟩ := mul_section _ (z⁻¹).isUnit hn q.isPrime.ne_top
  have he : l (R := R) (x*y) = r (x*y) := by
    rw [map_mul, ← hx', ← hy', mul_mul_mul_comm, Units.mul_inv, one_mul, map_mul]
  obtain ⟨a, ha : algebraMap R B _ = _⟩ :=
    (Algebra.IsEffective.of_faithfullyFlat R B _).mp (sub_eq_zero.mpr he)
  have : IsUnit a := by
    apply notMem_maximalIdeal.mp
    change a ∉ m.asIdeal
    rw [← hq]
    change algebraMap R B a ∉ q.asIdeal
    rw [ha]
    exact q.isPrime.mul_notMem hx hy
  have hu : IsUnit (x * y) := ha ▸ this.map _
  exact ⟨(isUnit_of_mul_isUnit_left hu).unit, hx'⟩

end OAI.NumberTheory.Transcendence.FF
