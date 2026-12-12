module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.LinearAlgebra
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Algorithms

/-!
# Working inside a common field

For matrices etc in L (e.g. ℂ, qbar), certified in K : IntermediateField ℚ L,
manual `pt_apply` lemmas with parameter K and proof obligations of membership.
Assume `SmallField K` (inferable from `Get K`).

If instead your common field E is in ℂ (but you work in e.g. qbar),
take `inside L E` as K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open IntermediateField Polytime _root_.Matrix

/-! ## SmallField -/

theorem smallHomPT : CanPT (ALLP
    (L : Type*) [Field L] [CharZero L] (K : IntermediateField ℚ L)
    (M : Type*) [Field M] [CharZero M] (E : IntermediateField ℚ M)
    (_ : K →ₐ[ℚ] E), SmallField E ⟶ₚ SmallField K) := by
  pt_intro L _ _ K M _ _ E f h
  have := h.small_nf
  pt_split
  · pt_apply little_le _ _ (LinearMap.finrank_le_finrank_of_injective
      (f := f.toLinearMap) f.injective)
    pt
  · have := FiniteDimensional.of_injective f.toLinearMap f.injective
    exact {}

theorem smallMono : CanPT (ALLP
    (L : Type*) [Field L] [CharZero L] (K E : IntermediateField ℚ L)
    (_ : K ≤ E), SmallField E ⟶ₚ SmallField K) := by
  pt_intro L _ _ K E h he
  pt_apply smallHomPT L K L E (inclusion h)
  pt

@[pt_rule]
theorem small_sup : CanPT (ALLP
    (L : Type*) [Field L] [CharZero L] (K E : IntermediateField ℚ L),
    SmallField K ⟶ₚ SmallField E ⟶ₚ SmallField (K ⊔ E)) := by
  pt_intro L _ _ K E hk he
  pt_split
  · pt_apply little_le _ _ (finrank_sup_le K E)
    pt
  · have := hk.small_nf
    have := he.small_nf
    infer_instance

@[pt_rule]
theorem small_map : CanPT (ALLP
    (L : Type*) [Field L] [CharZero L] (M : Type*) [Field M] [CharZero M]
    (K : IntermediateField ℚ L) (f : L →ₐ[ℚ] M),
    SmallField K ⟶ₚ SmallField (K.map f)) := by
  pt_intro L _ _ M _ _ K f h
  pt_apply smallHomPT M _ L K (K.equivMap f).symm.toAlgHom
  pt

@[pt_rule]
theorem small_comap : CanPT (ALLP
    (L : Type*) [Field L] [CharZero L] (M : Type*) [Field M] [CharZero M]
    (K : IntermediateField ℚ M) (f : L →ₐ[ℚ] M),
    SmallField K ⟶ₚ SmallField (K.comap f)) := by
  pt_intro L _ _ M _ _ K f h
  let E := K.comap f
  pt_apply smallHomPT L E M K
    ((f.comp E.val).codRestrict K.toSubalgebra (fun x => x.prop))
  pt

/-- Preimage of a field of complex numbers. -/
def inside (L : Type*) [Field L] [CharZero L] [Algebra L ℂ]
    (E : IntermediateField ℚ ℂ) : IntermediateField ℚ L :=
  E.comap (IsScalarTower.toAlgHom ℚ L ℂ)

@[pt_rule]
theorem small_inside : CanPT (ALLP
    (L : Type*) [Field L] [CharZero L] [Algebra L ℂ]
    (E : IntermediateField ℚ ℂ), SmallField E ⟶ₚ SmallField (inside L E)) := by
  unfold inside; pt

@[pt_rule]
theorem small_qPart : CanPT (ALLP E : IntermediateField ℚ ℂ,
    SmallField E ⟶ₚ SmallField (qPart E)) := by
  unfold qPart; pt

@[pt_rule]
theorem small_bot : CanPT (ALLP (L : Type*) [Field L] [CharZero L],
    SmallField (⊥ : IntermediateField ℚ L)) := by
  pt_intro L _ _
  pt_split
  · rw [IntermediateField.finrank_bot]; pt
  · infer_instance

theorem littleDegreeIn : CanPT (ALLP (L : Type*) [Field L] [CharZero L]
    (K : IntermediateField ℚ L), SmallField K ⟶ₚ
    ALLP (x : L) (_ : x ∈ K), Little (minpoly ℚ x).natDegree) := by
  pt_intro L _ _ K h x hx
  have := h.small_nf
  have alg : IsAlgebraic ℚ x := (Algebra.IsAlgebraic.isAlgebraic (⟨x,hx⟩ : K)).algHom K.val
  rw [← adjoin.finrank alg.isIntegral]
  pt_have hs := smallMono L ℚ⟮x⟯ K (adjoin_simple_le_iff.mpr hx)
  · pt
  · pt

theorem lowIn : CanPT (ALLP (L : Type*) [Field L] [CharZero L]
    (K : IntermediateField ℚ L), SmallField K ⟶ₚ
    ALLP (x : L) (_ : x ∈ K), Little ⌈Arith.height x⌉₊ ⟶ₚ Low x) := by
  pt_intro L _ _ K h x hx _
  pt_split
  · pt_split
    · pt_apply littleDegreeIn L K x hx; pt
    · pt
  · have := h.small_nf
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨x,hx⟩ : K)).algHom K.val

/-! ## Long computations -/

local macro "allIn " L:ident K:ident ", " A:term : term =>
  `(ALLP_FITS $L, ALLP $K:ident : IntermediateField ℚ $L, SmallField $K ⟶ₚ $A)

variable [LongArith]

theorem sumIn : CanPT (allIn L K, ALLP (ι : Type*) [PRep ι],
    INPUTP s : Finset ι, ALLP (f : ι → L) (_ : ∀ i ∈ s, f i ∈ K),
    (INPUTP i : ι, ALLP _ : i ∈ s, Get (f i)) ⟶ₚ
    Get (∑ i ∈ s, f i)) := by
  pt_intro L _ _ _ _ _ K _ ι _ s f hf alg
  pt_via ((∑ i ∈ s.attach, (⟨f i, hf i i.prop⟩ : K) : K) : L)
  · pt_have : INPUTP i : s, Get (f i)
    · pt_intro i
      pt_apply alg i i.prop
      pt
    pt
  · simp [Finset.sum_attach]

theorem prodIn : CanPT (allIn L K, ALLP (ι : Type*) [PRep ι],
    INPUTP s : Finset ι, ALLP (f : ι → L) (_ : ∀ i ∈ s, f i ∈ K),
    (INPUTP i : ι, ALLP _ : i ∈ s, Get (f i)) ⟶ₚ
    Get (∏ i ∈ s, f i)) := by
  pt_intro L _ _ _ _ _ K _ ι _ s f hf alg
  pt_via ((∏ i ∈ s.attach, (⟨f i, hf i i.prop⟩ : K) : K) : L)
  · pt_have : INPUTP i : s, Get (f i)
    · pt_intro i
      pt_apply alg i i.prop
      pt
    pt
  · simp [Finset.prod_attach]

theorem listSumIn : CanPT (allIn L K, INPUTP l : List L, ALLP _ : ∀ x ∈ l, x ∈ K,
    Get l.sum) := by
  pt_intro L _ _ _ _ _ K _ l h
  pt_via ((l.attach.map fun x => (⟨x.val, h _ x.prop⟩ : K)).sum : L)
  · pt
  · let l' := l.attach.map fun x => (⟨x.val, h _ x.prop⟩ : K)
    change K.val l'.sum = _
    rw [map_list_sum]
    simp [l', Function.comp_def]

theorem listProdIn : CanPT (allIn L K, INPUTP l : List L, ALLP _ : ∀ x ∈ l, x ∈ K,
    Get l.prod) := by
  pt_intro L _ _ _ _ _ K _ l h
  pt_via ((l.attach.map fun x => (⟨x.val, h _ x.prop⟩ : K)).prod : L)
  · pt
  · let l' := l.attach.map fun x => (⟨x.val, h _ x.prop⟩ : K)
    change K.val l'.prod = _
    rw [map_list_prod]
    simp [l', Function.comp_def]

theorem dotIn : CanPT (allIn L K, ALLP_IDX m, INPUTP x y : m → L,
    ALLP (_ : ∀ i, x i ∈ K) (_ : ∀ i, y i ∈ K), Get (x ⬝ᵥ y)) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ x y hx hy
  unfold dotProduct
  pt_apply sumIn L K m _ (fun i => x i * y i) (fun i _ => mul_mem (hx i) (hy i)) <;> pt

theorem mulVecIn : CanPT (allIn L K, ALLP_TAB m, ALLP_IDX n,
    INPUTP (A : Matrix m n L) (x : n → L),
    ALLP (_ : ∀ i j, A i j ∈ K) (_ : ∀ i, x i ∈ K), Get (A *ᵥ x)) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ n _ _ _ _ A x h hx
  pt_apply tabulatePT
  · pt
  · pt_intro i
    pt_apply dotIn L K n (A i) x (h i) hx <;> pt

theorem mulMatrixIn : CanPT (allIn L K, ALLP_TAB m, ALLP_IDX n, ALLP_TAB o,
    INPUTP (A : Matrix m n L) (B : Matrix n o L),
    ALLP (_ : ∀ i j, A i j ∈ K) (_ : ∀ i j, B i j ∈ K), Get (A * B)) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ n _ _ _ _ o _ _ _ A B h g
  pt_apply matrixPT
  · pt
  · pt
  · pt_intro i j
    pt_apply dotIn L K n (A i) (fun k => B k j) (h i) (fun k => g k j) <;> pt

theorem detIn : CanPT (allIn L K, ALLP_IDX n, ALLP [DecidableEq n],
    INPUTP A : Matrix n n L, ALLP _ : ∀ i j, A i j ∈ K, Get A.det) := by
  pt_intro L _ _ _ _ _ K _ n _ _ _ _ _ A h
  pt_via ((of fun i j => (⟨A i j,h i j⟩ : K)).det : L)
  · pt
  · exact K.val.toRingHom.map_det _

theorem invMatrixIn : CanPT (allIn L K, ALLP_IDX n, ALLP [DecidableEq n],
    INPUTP A : Matrix n n L, ALLP _ : ∀ i j, A i j ∈ K, Get A⁻¹) := by
  pt_intro L _ _ _ _ _ K _ n _ _ _ _ _ A h
  pt_auto pt_have := detIn L K n A h
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  pt_have : Get A.adjugate
  · pt_apply matrixPT
    · pt
    · pt
    · pt_intro i j
      rw [adjugate_apply]
      pt_apply detIn L K
      · intro k l
        rw [updateRow_apply, Pi.single_apply]
        split <;> [split; exact h ..] <;> simp
      all_goals pt
  · pt

/-! ## Field linear algebra -/

theorem skeletonIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP A : Matrix m n L, ALLP _ : ∀ i j, A i j ∈ K,
    FINDP p : Finset n × Matrix n m L, OAI.LinearAlgebra.Matrix.IsColumnSkeleton A p.1 p.2 ∧ ∀ i j, p.2 i j ∈ K) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ A h
  pt_auto pt_obtain p hp := skeletonPT K m n (of fun i j => (⟨A i j,h i j⟩ : K))
  pt_use (p.1, p.2.map (fun x : K => (x : L)))
  · pt
  · exact ⟨hp.map K.val.toRingHom, fun i j => (p.2 i j).prop⟩

omit [LongArith] in
theorem mem_mulVec {L : Type*} [Field L] [CharZero L] {K : IntermediateField ℚ L}
    {m n : Type*} [Fintype n] {A : Matrix m n L} {x : n → L}
    (h : ∀ i j, A i j ∈ K) (hx : ∀ j, x j ∈ K) (i) : (A *ᵥ x) i ∈ K :=
  sum_mem (fun _ _ => mul_mem (h _ _) (hx _))

theorem solveIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (A : Matrix m n L) (b : m → L),
    ALLP (_ : ∀ i j, A i j ∈ K) (_ : ∀ i, b i ∈ K) (_ : ∃ x, A *ᵥ x = b),
    FINDP x, A *ᵥ x = b ∧ ∀ i, x i ∈ K) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ A b h hb hsol
  pt_auto pt_obtain p hp := skeletonIn L K m n A h
  pt_use p.2 *ᵥ b
  · pt_apply mulVecIn L K n m p.2 b hp.2 hb <;> pt
  · exact ⟨(hp.1.solve_iff _).mp hsol, mem_mulVec hp.2 hb⟩

theorem solvableIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (A : Matrix m n L) (b : m → L),
    ALLP (_ : ∀ i j, A i j ∈ K) (_ : ∀ i, b i ∈ K),
    Get (∃ x, A *ᵥ x = b)) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ A b h hb
  pt_auto pt_obtain p hp := skeletonIn L K m n A h
  pt_auto pt_have := mulVecIn L K n m p.2 b hp.2 hb
  pt_auto pt_have := mulVecIn L K m n A (p.2 *ᵥ b) h (mem_mulVec hp.2 hb)
  rw [hp.1.solve_iff b]
  pt

theorem rankIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP A : Matrix m n L, ALLP _ : ∀ i j, A i j ∈ K, Get A.rank) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ A h
  pt_auto pt_obtain p hp := skeletonIn L K m n A h
  rw [hp.1.rank]; pt

theorem liIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP v : n → m → L, ALLP _ : ∀ i j, v i j ∈ K, Get (LinearIndependent L v)) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ v h
  pt_auto pt_have := rankIn L K m n (of v)ᵀ (fun i j => h j i)
  pt_via (Fintype.card n = (of v)ᵀ.rank)
  · pt
  · rw [linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_cols]; rfl

theorem selectIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP v : n → m → L, ALLP _ : ∀ i j, v i j ∈ K,
    FINDP s : Finset n,
      LinearIndependent L (fun i : s => v i) ∧
      Submodule.span L (Set.range (fun i : s => v i)) = Submodule.span L (Set.range v)) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ v h
  pt_auto pt_obtain p hp := skeletonIn L K m n (of v)ᵀ (fun i j => h j i)
  pt_use p.1
  · pt
  · exact ⟨hp.1.linearIndependent_cols,hp.1.span⟩

theorem memSpanIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (v : n → m → L) (x : m → L),
    ALLP (_ : ∀ i j, v i j ∈ K) (_ : ∀ i, x i ∈ K),
    Get (x ∈ Submodule.span L (Set.range v))) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ v x h hx
  pt_via (∃ c, (of v)ᵀ *ᵥ c = x)
  · pt_apply solvableIn L K m n (of v)ᵀ x (fun i j => h j i) hx <;> pt
  · change (x ∈ LinearMap.range (of v)ᵀ.mulVecLin) = _
    rw [range_mulVecLin]; rfl

theorem combinationIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (v : n → m → L) (x : m → L),
    ALLP (_ : ∀ i j, v i j ∈ K) (_ : ∀ i, x i ∈ K)
      (_ : x ∈ Submodule.span L (Set.range v)),
    FINDP c : n → L, ∑ i, c i • v i = x ∧ ∀ i, c i ∈ K) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ v x h hx hm
  have h' : x ∈ LinearMap.range (of v)ᵀ.mulVecLin := by rw [range_mulVecLin]; exact hm
  pt_auto pt_obtain c hc := solveIn L K m n (of v)ᵀ x (fun i j => h j i) hx h'
  pt_use c
  · pt
  · rw [mulVec_transpose, vecMul_eq_sum] at hc
    exact hc

theorem kernelIn : CanPT (allIn L K, ALLP_IDX m, ALLP_IDX n,
    INPUTP A : Matrix m n L, ALLP _ : ∀ i j, A i j ∈ K,
    FINDP p : (Σ t : ℕ, Fin t → n → L),
      LinearIndependent L p.2 ∧
      Submodule.span L (Set.range p.2) = LinearMap.ker A.mulVecLin ∧
      ∀ i j, p.2 i j ∈ K) := by
  pt_intro L _ _ _ _ _ K _ m _ _ _ _ n _ _ _ _ A h
  classical
  pt_auto pt_obtain p hp := skeletonIn L K m n A h
  pt_have : Get p.1ᶜ
  · pt_change Get (Finset.univ \ p.1)
    pt
  pt_auto pt_obtain t e := enum_equiv ↥(p.1ᶜ : Finset n)
  pt_auto pt_have := mulMatrixIn L K n m n p.2 A hp.2 h
  pt_use ⟨t, fun j => (1-p.2*A).col (e.symm j)⟩
  · pt
  · refine ⟨hp.1.kernel.1.comp _ e.symm.injective, ?_, fun j i => ?_⟩
    · change Submodule.span L (Set.range
        ((fun j : ↥(p.1ᶜ : Finset n) => (1-p.2*A).col j) ∘ e.symm)) = _
      rw [e.symm.surjective.range_comp]
      exact hp.1.kernel.2
    · change (1-p.2*A : Matrix n n L) i _ ∈ K
      rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
      exact sub_mem (by split <;> simp) (sum_mem (fun _ _ => mul_mem (hp.2 _ _) (h _ _)))

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
