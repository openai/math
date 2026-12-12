module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoTensor
public import OAI.NumberTheory.Transcendence.Eff.MatrixRank

/-!
# Completion of geometric expressions

Given subspace answers etc. on period data, we can meet
the `GeoAlgorithm` expression completion requirement.
-/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate

lemma can_linSpace_range : Can (
    ALL (n m R : Type) [DecidableEq n] [Fintype n] [Fintype m] [Field R] [Algebra R ℂ]
      [ERep n] [ERep m] [ERep R],
      listAll m ⟶ₑ INPUT A : Matrix n m R,
        linSpace R (A.map (algebraMap R ℂ)).mulVecLin.range) := by
  eff_intro n m R _ _ _ _ _ _ _ _ h A
  eff_obtain l hl := h
  eff_use l.map A.col
  · eff
  rw [range_mulVecLin]
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨A.col i, List.mem_map_of_mem (hl i), rfl⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨i,rfl⟩

namespace GeoExpr

open scoped KZScope

variable {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma goodSub_iff (X : Sys K n) (b : Matrix n m ℚ) :
    GoodSub X b ↔ Function.Injective (b.map (algebraMap ℚ ℂ)).mulVec ∧
      X.IsSub (b.map (algebraMap ℚ ℂ)).mulVecLin.range := by
  refine ⟨fun ⟨_,h⟩ => ⟨h.2,h.1.range⟩, ?_⟩
  rintro ⟨hi,h⟩
  obtain ⟨Y,hY⟩ := h.exists_domain (isRationalPoint_matrix_iff_range.mpr ⟨b,rfl⟩) hi
  exact ⟨Y,hY,hi⟩

lemma Mono.dual {X : Sys K n} {Y : Sys K m} {b : Matrix m n ℚ}
    (h : Mono X Y b) : Epi Y.dual X.dual bᵀ :=
  ⟨h.1.dual, msurj_transpose.mpr h.2⟩

lemma Epi.dual {X : Sys K n} {Y : Sys K m} {b : Matrix m n ℚ}
    (h : Epi X Y b) : Mono Y.dual X.dual bᵀ :=
  ⟨h.1.dual, minj_transpose.mpr h.2⟩

lemma goodQuot_iff (X : Sys K n) (b : Matrix m n ℚ) :
    GoodQuot X b ↔ GoodSub X.dual bᵀ :=
  ⟨fun ⟨Y,h⟩ => ⟨Y.dual,h.dual⟩, fun ⟨Y,h⟩ => ⟨Y.dual,by simpa using h.dual⟩⟩

lemma dRSub_range_mul (X : Sys K n) (f : Matrix n m ℂ) :
    X.dRSub f.mulVecLin.range = (X.P.val * f).mulVecLin.range := by
  simpa [RSys.dR] using (RSys.trivialSys _ _ m).dRSub_range X f

lemma trySub_of_answers [KZPI] [KZAPI] : Can (
    ALL (K : IntermediateField ℚ ℂ) (i j : EFI) (X : Sys K i),
      getE i ⟶ₑ getE j ⟶ₑ enumerate K ⟶ₑ getE X.P.val ⟶ₑ subspaceAnswers X ⟶ₑ
      INPUT b : Matrix i j ℚ, trySub X b) := by
  eff_intro K i j X _ _ _ _ a b
  eff_split
  · rw [goodSub_iff]
    eff_have : getE (X.IsSub (b.map (algebraMap ℚ ℂ)).mulVecLin.range)
    · eff_apply a _ eff_snd eff_snd eff_snd
      eff_apply can_linSpace_range <;> eff
    eff
  eff_intro h
  eff_obtain d hd : FIND d : Matrix i j K,
    Function.Injective (d.map (algebraMap K ℂ)).mulVec ∧
    X.dRSub (b.map (algebraMap ℚ ℂ)).mulVecLin.range =
      (d.map (algebraMap K ℂ)).mulVecLin.range
  · eff_search
    · obtain ⟨Y,m⟩ := h
      obtain ⟨d,hd⟩ := isRationalPoint_matrix_iff_range.mp m.1.rat_dR
      exact ⟨d,hd.symm ▸ (Y.minj_dR X).mpr m.2,hd.symm ▸ Y.dRSub_range X _⟩
    · eff
    · simp_rw [dRSub_range_mul]
      eff
  rw [goodSub_iff] at h
  obtain ⟨Y,hY,hYd⟩ := RSys.exists_mono_dR
    (isRationalPoint_matrix_iff_range.mpr ⟨b,rfl⟩)
    (isRationalPoint_matrix_iff_range.mpr ⟨d,rfl⟩)
    h.1 hd.1 hd.2 h.2.stable
  eff_use Y
  eff_split
  · eff_use d
    · eff
    · exact hYd.symm
  · exact ⟨hY,h.1⟩

lemma tryQuot_dual : Can (
    ALL (K : IntermediateField ℚ ℂ) (i j : EFI) (X : Sys K i)
      (b : Matrix j i ℚ),
      trySub X.dual bᵀ ⟶ₑ tryQuot X b) := by
  eff_intro K i j X b a
  unfold tryQuot
  rw [goodQuot_iff]
  eff_split
  · eff
  eff_intro h
  eff_obtain Y m d hd := a eff_snd h
  eff_use Y.dual
  eff_split
  · eff_use dᵀ
    · eff
    have v := Y.dR_dual X.dual (bᵀ.map (algebraMap ℚ ℂ))
    rw [← hd, RSys.dual_dual] at v
    exact v.symm
  · simpa using m.dual

end GeoExpr

variable [KZAPI] [KZPI] {geo : GeoPred}

lemma sysPeriod_sub (hg : ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
      (geo K).TensorClosed)
    (ha : SysReduction (sysPeriodData geo) geoAnswers)
    (hen : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ enumerate K)) :
    SysSubEff (sysPeriodData geo) where
  sub := by
    eff_intro K _ i j X b _ _ _ d _
    eff_apply GeoExpr.trySub_of_answers K i j
    · eff
    · eff
    · eff
    · eff_apply d eff_body eff_stop
    · eff_apply ha.can K i X eff_snd eff_fst <;> eff
    · eff
  quot := by
    eff_intro K _ i j X b _ _ _ _ _
    eff_have d := (sysPeriod_tensor geo hg).dual K i X
    · eff
    · eff
    · eff
    eff_apply GeoExpr.tryQuot_dual K i j
    eff_apply GeoExpr.trySub_of_answers K i j
    · eff
    · eff
    · eff
    · eff_apply d eff_body eff_stop
    · eff_apply ha.can K i X.dual eff_snd eff_fst <;> eff
    · eff

/-- Geometric algorithm reduced to period data answers. -/
theorem geo_algorithm_of_period {seed : SysData}
    (hg : ∀ (K : IntermediateField ℚ ℂ) [NumberField K],
      geo K = (admitsData seed K).Generate)
    (hs : SysReduction seed (sysPeriodData geo))
    (ha : SysReduction (sysPeriodData geo) geoAnswers)
    (hen : Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ enumerate K))
    (hnf : ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Can (nfData K)) :
    GeoAlgorithm geo seed ∧ GeoByPeriod geo seed := by
  have h (K) [NumberField (K : IntermediateField ℚ ℂ)] : (geo K).TensorClosed := by
    rw [hg]
    exact RSys.Pred.tensorClosed_generate _
  have ht := sysPeriod_tensor geo h
  refine ⟨geo_algorithm_of_data ht (sysPeriod_sub h ha hen) hs ha hg ?_,
    ⟨GeoExpr.reduction ht hs,ha⟩⟩
  intro K inst
  exact (((hen.spec K).spec inst).mp (hnf K)).of_enumerate

end OAI.NumberTheory.Transcendence.Effective
