module

public import OAI.RingTheory.Frobenius.ExtendBasis
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Unramified.Field

/-!
# p-bases in field extensions

* `pRank_eq_of_finite`: a finite extension preserves the p-rank.
* `pRank_le_of_isAlgebraic`: an algebraic extension cannot increase it.
* `IsPBasis.of_isSeparable`: a separable (algebraic) extension carries
  p-bases to p-bases.
* `isSeparable_iff_pField_eq_top`: a finitely generated field extension
  is separable algebraic iff the smaller field p-spans the larger field.
* `IsPBasis.isSeparable_iff`: an algebraic extension is separable iff a
  given p-basis remains p-independent.
-/

public noncomputable section

namespace OAI.RingTheory.Frobenius

variable {p : ℕ} {K L M : Type*} [Field K] [Field L] [Field M]

theorem pRank_ringEquiv (p : ℕ) (e : K ≃+* L) : pRank p K = pRank p L := by
  apply le_antisymm
  · exact pRank_le_iff.mpr fun n _ hx =>
      pRank_le_iff.mp le_rfl n _ (hx.map e e.bijective)
  · exact pRank_le_iff.mpr fun n _ hx =>
      pRank_le_iff.mp le_rfl n _ (hx.map e.symm e.symm.bijective)

/-! ## p-rank in algebraic extensions -/

private def fieldDegree (f : K →+* L) : ℕ :=
  letI := f.toAlgebra
  Module.finrank K L

private theorem fieldDegree_algebraMap [a : Algebra K L] :
    fieldDegree (algebraMap K L) = Module.finrank K L := by
  have he : (algebraMap K L).toAlgebra = a := Algebra.algebra_ext _ _ fun _ => rfl
  unfold fieldDegree
  rw [he]

private theorem fieldDegree_ringEquiv (e : K ≃+* L) : fieldDegree (e : K →+* L) = 1 := by
  let := (e : K →+* L).toAlgebra
  exact Module.finrank_of_bijective_algebraMap (R := K) (S := L) e.bijective

private theorem fieldDegree_comp (g : L →+* M) (f : K →+* L) :
    fieldDegree (g.comp f) = fieldDegree f * fieldDegree g := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.finrank_mul_finrank K L M).symm

private theorem fieldDegree_eq_finrank (f : K →+* L) :
    fieldDegree f = Module.finrank f.fieldRange L := by
  change fieldDegree ((algebraMap f.fieldRange L).comp
    (f.rangeRestrictFieldEquiv : K →+* f.fieldRange)) = _
  rw [fieldDegree_comp, fieldDegree_ringEquiv, fieldDegree_algebraMap, one_mul]

private theorem enat_ext {a b : ℕ∞} (h : ∀ n : ℕ, a = n ↔ b = n) :
    a = b := by
  by_cases ha : a = ⊤
  · by_cases hb : b = ⊤
    · rw [ha, hb]
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    exact (h n).mpr rfl
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  exact ((h n).mp rfl).symm

variable [Fact p.Prime] [CharP K p] [Algebra K L]

section
variable (p K L)

/-- A finite extension preserves the p-rank, by the tower law applied to
the commutative square with Frobenius. -/
theorem pRank_eq_of_finite [Module.Finite K L] :
    pRank p L = pRank p K := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hf : (frobenius L p).comp (algebraMap K L) =
      (algebraMap K L).comp (frobenius K p) :=
    RingHom.ext fun x => (map_pow _ x p).symm
  have hd := congrArg fieldDegree hf
  rw [fieldDegree_comp, fieldDegree_comp, fieldDegree_algebraMap, mul_comm (fieldDegree _)] at hd
  have he := Nat.eq_of_mul_eq_mul_left Module.finrank_pos hd
  apply enat_ext
  intro n
  rw [pRank_eq_iff_finrank, pRank_eq_iff_finrank, ← fieldDegree_eq_finrank, he,
    fieldDegree_eq_finrank]

theorem pRank_le_of_isAlgebraic [Algebra.IsAlgebraic K L] :
    pRank p L ≤ pRank p K := by
  rw [pRank_le_iff]
  intro n x hx
  let E := IntermediateField.adjoin K (Set.range x)
  have : Module.Finite K E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let y : Fin n → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  rw [← pRank_eq_of_finite p K E]
  exact pRank_le_iff.mp le_rfl n y (.of_map E.val hx E.val.injective)

end

/-! ## Base change along a separable extension

For any K-basis of L, the p-th powers are also a basis by separability.
Computing coordinates of `pSum` against this second basis thus yields
`pSum` expressions over K, reducing p-independence to K.
-/

variable {ι : Type*} [Finite ι] {x : ι → K}

section

variable {J : Type*} {b b' : Module.Basis J K L}

private theorem coord_pow (hb : ∀ j, b' j = b j ^ p) (j : J) (z : L) :
    b'.coord j (z ^ p) = b.coord j z ^ p := by
  classical
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hm : z ∈ Submodule.span K (Set.range b) := b.span_eq.ge trivial
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [← hb, b'.coord_apply, b.coord_apply,
        b'.repr_self_apply, b.repr_self_apply]
    split
    · rw [one_pow]
    · rw [zero_pow (NeZero.ne p)]
  | zero =>
    rw [zero_pow (NeZero.ne p), map_zero, map_zero, zero_pow (NeZero.ne p)]
  | add _ _ _ _ h₁ h₂ =>
    rw [add_pow_char, map_add, map_add, add_pow_char, h₁, h₂]
  | smul _ _ _ h =>
    rw [smul_pow, map_smul, map_smul, smul_pow, h]

theorem coord_pSum (hb : ∀ j, b' j = b j ^ p) (j : J) (x : ι → K)
    (c : (ι → Fin p) → L) :
    b'.coord j (pSum p (fun i => algebraMap K L (x i)) c) =
      pSum p x (fun e => b.coord j (c e)) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, pSum_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← map_pMonomial, mul_comm, ← Algebra.smul_def, map_smul, coord_pow hb, smul_eq_mul, mul_comm]

variable [Algebra.IsSeparable K L]

variable (p) in
theorem exists_basis_pow (b : Module.Basis J K L) :
    ∃ b' : Module.Basis J K L, ∀ j, b' j = b j ^ p := by
  have h₁ := b.linearIndependent.map_pow_expChar_pow_of_isSeparable p 1
  have h₂ := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 b.span_eq
  rw [pow_one] at h₁ h₂
  exact ⟨.mk h₁ h₂.ge, Module.Basis.mk_apply _ _⟩

variable (L) in
theorem IsPIndependent.of_isSeparable (hx : IsPIndependent p x) :
    IsPIndependent p (fun i => algebraMap K L (x i)) := by
  let b := Module.Free.chooseBasis K L
  obtain ⟨b', hb⟩ := exists_basis_pow p b
  intro c d he
  funext e
  apply b.ext_elem
  intro j
  have hj := congrArg (b'.coord j) he
  rw [coord_pSum hb, coord_pSum hb] at hj
  exact congrFun (hx hj) e

theorem isPIndependent_map_iff_of_isSeparable :
    IsPIndependent p (fun i => algebraMap K L (x i)) ↔ IsPIndependent p x :=
  ⟨fun h => .of_map _ h (algebraMap K L).injective,
    IsPIndependent.of_isSeparable L⟩

variable (p K L) in
theorem pRank_eq_of_isSeparable : pRank p L = pRank p K := by
  refine le_antisymm (pRank_le_of_isAlgebraic p K L) (pRank_le_iff.mpr fun n _ h => ?_)
  exact pRank_le_iff.mp le_rfl n _ (h.of_isSeparable L)

variable (p K L) in
theorem pField_eq_top_of_isSeparable :
    pField p (Set.range (algebraMap K L)) = ⊤ := by
  let E : IntermediateField K L :=
    (pField p (Set.range (algebraMap K L))).toIntermediateField
      (fun z => subset_pField ⟨z, rfl⟩)
  have hE : IntermediateField.adjoin K Set.univ ≤ E := by
    rw [IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable' K L _ p,
        IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, -, rfl⟩
    exact pow_mem_pField p _ z
  exact top_unique (fun _ _ => hE (IntermediateField.subset_adjoin K _ trivial))

variable (L) in
theorem IsPSpanning.of_isSeparable (hx : IsPSpanning p x) :
    IsPSpanning p (fun i => algebraMap K L (x i)) := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [isPSpanning_iff_pField_eq_top, eq_top_iff,
      ← pField_eq_top_of_isSeparable p K L, pField_le_pField]
  rintro _ ⟨z, rfl⟩
  obtain ⟨c, rfl⟩ := hx z
  rw [map_pSum]
  exact mem_pField_range.mpr ⟨_, rfl⟩

theorem isPSpanning_map_iff_of_isSeparable :
    IsPSpanning p (fun i => algebraMap K L (x i)) ↔ IsPSpanning p x := by
  classical
  refine ⟨fun h z => ?_, IsPSpanning.of_isSeparable L⟩
  let b := Module.Free.chooseBasis K L
  obtain ⟨b', hb⟩ := exists_basis_pow p b
  obtain ⟨j⟩ := b.index_nonempty
  obtain ⟨c, hc⟩ := h (z • b' j)
  refine ⟨fun e => b.coord j (c e), ?_⟩
  rw [← coord_pSum hb, hc, map_smul, b'.coord_apply, b'.repr_self_apply,
      ite_eq_left rfl, smul_eq_mul, mul_one]

theorem isPBasis_map_iff_of_isSeparable :
    IsPBasis p (fun i => algebraMap K L (x i)) ↔ IsPBasis p x :=
  and_congr isPIndependent_map_iff_of_isSeparable isPSpanning_map_iff_of_isSeparable

variable (L) in
theorem IsPBasis.of_isSeparable (hx : IsPBasis p x) :
    IsPBasis p (fun i => algebraMap K L (x i)) :=
  isPBasis_map_iff_of_isSeparable.mpr hx

end

/-! ## Criteria for separability -/

/-- Agreement modulo a square-zero ideal implies agreement on p-th
powers; hence if the smaller field p-spans, the extension is formally
unramified. -/
theorem formallyUnramified_of_pField_eq_top
    (h : pField p (Set.range (algebraMap K L)) = ⊤) :
    Algebra.FormallyUnramified K L := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g he
  have hall : (pField p (Set.range (algebraMap K L))).toSubring ≤
      (f.equalizer g).toSubring := by
    apply pField_le_subring
    · intro z
      apply (f.mem_equalizer g _).mpr
      cases subsingleton_or_nontrivial B
      · exact Subsingleton.elim _ _
      have := charP_of_injective_algebraMap (algebraMap K B).injective p
      have hz : f z - g z ∈ I := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp
        (AlgHom.congr_fun he z)
      have hIp : I ^ p ≤ ⊥ :=
        (Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le).trans hI.le
      rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
      exact hIp (Ideal.pow_mem_pow hz p)
    · rintro _ ⟨z, rfl⟩
      exact (f.equalizer g).algebraMap_mem z
  rw [h] at hall
  exact AlgHom.ext fun z => (f.mem_equalizer g z).mp (hall trivial)

variable (p K L) in
theorem isSeparable_iff_pField_eq_top [Algebra.EssFiniteType K L] :
    Algebra.IsSeparable K L ↔ pField p (Set.range (algebraMap K L)) = ⊤ :=
  ⟨fun _ => pField_eq_top_of_isSeparable p K L,
    fun h => (Algebra.FormallyUnramified.iff_isSeparable K L).mp
      (formallyUnramified_of_pField_eq_top h)⟩

theorem IsPSpanning.isSeparable [Algebra.EssFiniteType K L]
    (h : IsPSpanning p (fun i => algebraMap K L (x i))) :
    Algebra.IsSeparable K L := by
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [isSeparable_iff_pField_eq_top p K L, eq_top_iff, ← h.pField_eq_top]
  exact pField_mono (Set.range_subset_iff.mpr fun i => ⟨_, rfl⟩)

open IntermediateField in
/-- An algebraic extension is separable iff a fixed p-basis of the
base remains p-independent. For sufficiency, it suffices to check that
every finite subextension is separable. In such a subextension the
family automatically p-spans, by equality of p-ranks. -/
theorem IsPBasis.isSeparable_iff [Algebra.IsAlgebraic K L]
    (hx : IsPBasis p x) :
    Algebra.IsSeparable K L ↔ IsPIndependent p (fun i => algebraMap K L (x i)) := by
  refine ⟨fun _ => hx.independent.of_isSeparable L, fun h => ⟨fun z => ?_⟩⟩
  rw [← isSeparable_adjoin_simple_iff_isSeparable]
  let E := K⟮z⟯
  have : Module.Finite K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hy : IsPIndependent p (fun i => algebraMap K E (x i)) :=
    .of_map E.val h E.val.injective
  have hr : pRank p E ≤ Nat.card ι := by rw [pRank_eq_of_finite p K E, hx.pRank_eq]
  exact (hy.isPBasis hr).spanning.isSeparable

end OAI.RingTheory.Frobenius
