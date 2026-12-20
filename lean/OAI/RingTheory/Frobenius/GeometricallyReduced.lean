module

public import OAI.RingTheory.Frobenius.PBasis
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
# p-bases and geometric reducedness

We show a geometrically reduced field extension preserves p-independence;
conversely this property, applied to a p-basis, suffices. Here
p-independence is used only for finite families.
-/

public noncomputable section

open TensorProduct

namespace OAI.RingTheory.Frobenius

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] {p : ℕ}
  [Fact p.Prime] [CharP K p] {ι : Type*} [Finite ι] {x : ι → K}

private theorem independent_of_reduced (C : Type*) [Field C] [IsAlgClosed C] [Algebra K C]
    [IsReduced (C ⊗[K] L)]
    (hx : IsPIndependent p x) :
    IsPIndependent p (fun i => algebraMap K L (x i)) := by
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    K C L (algebraMap K L).injective
  have := charP_of_injective_algebraMap (algebraMap K C).injective p
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  have := charP_of_injective_algebraMap (algebraMap K (C ⊗[K] L)).injective p
  let := Fintype.ofFinite (ι → Fin p)

  -- p-th roots of p-monomials are linearly independent over K
  choose z hz using fun e : ι → Fin p =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap K C (pMonomial x e)) (NeZero.pos p)
  have hz' : LinearIndependent K z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : pSum p x c = 0 := by
      apply (algebraMap K C).injective
      replace hc := congrArg (· ^ p) hc
      rw [sum_pow_char] at hc
      simpa only [Algebra.smul_def, mul_pow, hz, pSum_eq,
        map_sum, map_mul, map_pow, map_zero, zero_pow (NeZero.ne p)] using hc
    exact fun e => congrFun ((isPIndependent_iff ..).mp hx c hc') e

  rw [isPIndependent_iff]
  intro c hc
  have h : ∑ e, z e ⊗ₜ[K] c e = 0 := by
    apply IsNilpotent.eq_zero
    use p
    rw [sum_pow_char]
    have h1 (e : ι → Fin p) :
        (z e ⊗ₜ[K] c e) ^ p =
          (1 : C) ⊗ₜ[K] (c e ^ p * pMonomial (fun i => algebraMap K L (x i)) e) := by
      rw [Algebra.TensorProduct.tmul_pow, hz, Algebra.algebraMap_eq_smul_one,
        smul_tmul, Algebra.smul_def, map_pMonomial, mul_comm]
    simp_rw [h1]
    rw [← tmul_sum, ← pSum_eq, hc, tmul_zero]

  have hh := congrArg (TensorProduct.comm K C L) h
  have hz'' := Module.Flat.linearIndependent_one_tmul (S := L) hz'
  rw [Fintype.linearIndependent_iff] at hz''
  funext e
  refine hz'' c ?_ e
  simpa only [map_sum, map_zero, comm_tmul, smul_tmul', smul_eq_mul, mul_one] using hh

theorem IsPIndependent.of_isGeometricallyReduced [Algebra.IsGeometricallyReduced K L]
    (hx : IsPIndependent p x) :
    IsPIndependent p (fun i => algebraMap K L (x i)) :=
  independent_of_reduced L (AlgebraicClosure K) hx

variable {L}

/-- If a p-spanning family in K remains p-independent in L, then linear
independence over K is preserved by Frobenius. -/
theorem linearIndependent_pow_of_isPIndependent (hx : IsPSpanning p x)
    (h : IsPIndependent p (fun i => algebraMap K L (x i)))
    {J : Type*} {b : J → L} (hb : LinearIndependent K b) :
    LinearIndependent K (fun j => b j ^ p) := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [linearIndependent_iff'] at hb ⊢
  intro s c hc
  choose d hd using fun j => hx (c j)
  have H : ∑ j ∈ s, b j • (fun e => algebraMap K L (d j e)) = 0 := by
    apply (isPIndependent_iff ..).mp h
    rw [pSum_sum]
    simp_rw [pSum_smul, ← map_pSum, hd]
    simpa only [Algebra.smul_def, mul_comm] using hc
  intro j hj
  have hd0 : d j = 0 := by
    funext e
    refine hb s (fun j => d j e) ?_ j hj
    simp_rw [Algebra.smul_def]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_comm] using congrFun H e
  rw [← hd, hd0, pSum_zero]

omit [CharP K p] in
private theorem reduced_of_independent
    {A : Type*} [CommRing A] [CharP A p] [Algebra K A]
    {J : Type*} (b : Module.Basis J K A) (hb : LinearIndependent K (fun j => b j ^ p)) :
    IsReduced A := by
  rw [linearIndependent_iff'] at hb
  rw [isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
  intro z hz
  rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum] at hz ⊢
  rw [sum_pow_char] at hz
  simp_rw [smul_pow] at hz
  refine Finset.sum_eq_zero fun j hj => ?_
  have h := hb _ _ hz j hj
  rw [(pow_eq_zero_iff (NeZero.ne p)).mp h, zero_smul]

/-- Base change to a field is reduced when a p-spanning family remains
p-independent. -/
theorem reduced_tensor_of_isPIndependent (hx : IsPSpanning p x)
    (h : IsPIndependent p (fun i => algebraMap K L (x i)))
    (C : Type*) [Field C] [Algebra K C] :
    IsReduced (C ⊗[K] L) := by
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    K C L (algebraMap K L).injective
  have := charP_of_injective_algebraMap (algebraMap K (C ⊗[K] L)).injective p
  let b := Module.Free.chooseBasis K L
  apply reduced_of_independent (p := p) (b.baseChange C)
  simp_rw [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_pow, one_pow]
  exact Module.Flat.linearIndependent_one_tmul
    (linearIndependent_pow_of_isPIndependent hx h b.linearIndependent)

theorem isGeometricallyReduced_of_isPIndependent (hx : IsPSpanning p x)
    (h : IsPIndependent p (fun i => algebraMap K L (x i))) :
    Algebra.IsGeometricallyReduced K L :=
  (Algebra.isGeometricallyReduced_field_iff ..).mpr (reduced_tensor_of_isPIndependent hx h _)

variable (L)

theorem IsPBasis.isGeometricallyReduced_iff (hx : IsPBasis p x) :
    Algebra.IsGeometricallyReduced K L ↔
      IsPIndependent p (fun i => algebraMap K L (x i)) :=
  ⟨fun _ => hx.independent.of_isGeometricallyReduced L,
    isGeometricallyReduced_of_isPIndependent hx.spanning⟩

end OAI.RingTheory.Frobenius
