module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Subobjects

* `dRSub`, `IsSub` API.
* `isSub_iff_gen`: criterion for a subobject in terms of generators.
* Subobjects occur as ranges of monomorphisms, and also as kernels of epimorphisms.
  `IsSub.exists_mono`, `IsSub.exists_epi`, and variants prescribing matrices.
* `exists_factor` for morphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)

open Module (finrank)

/-! ## Transport -/

variable (S : Submodule ℂ (n → ℂ)) (T : Submodule ℂ (m → ℂ))
variable (f : Matrix m n ℂ)

lemma dRSub_eq_glSub : X.dRSub S = glSub X.P S := rfl

lemma dRSub_injective : Injective X.dRSub := (glSub X.P).injective

lemma finrank_dRSub : finrank ℂ (X.dRSub S) = finrank ℂ S :=
  finrank_glSub X.P S

lemma P_mem_dRSub (v : n → ℂ) :
    X.P.val *ᵥ v ∈ X.dRSub S ↔ v ∈ S :=
  gl_mem_glSub X.P S

lemma dRSub_map :
    Y.dRSub (S.map f.mulVecLin) = (X.dRSub S).map (X.dR Y f).mulVecLin :=
  msq_glSub_map (X.dR_comm Y f) S

lemma dRSub_comap :
    X.dRSub (T.comap f.mulVecLin) = (Y.dRSub T).comap (X.dR Y f).mulVecLin :=
  msq_glSub_comap (X.dR_comm Y f) T

lemma dRSub_range : Y.dRSub f.mulVecLin.range = (X.dR Y f).mulVecLin.range :=
  msq_glSub_range (X.dR_comm Y f)

lemma dRSub_ker : X.dRSub f.mulVecLin.ker = (X.dR Y f).mulVecLin.ker :=
  msq_glSub_ker (X.dR_comm Y f)

lemma dRSub_dotPerp : X.dual.dRSub (dotPerp S) = dotPerp (X.dRSub S) :=
  (dotPerp_glSub _ _).symm

lemma twistSub_dRSub (σ : GalC) :
    twistSub σ (X.dRSub S) = X.dRSub (glSub (X.jump σ) (twistSub σ S)) := by
  rw [dRSub_eq_glSub, twistSub_glSub, ← P_mul_jump, glSub_mul, dRSub_eq_glSub]

variable {X Y Z W S T f}

lemma definedOver_dRSub_iff (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (X.dRSub S)) ↔
      ∀ σ, Fixes σ K → MatStable (X.jump σ).val S := by
  rw [definedOver_iff_twistSub]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [twistSub_dRSub, h.twistSub_eq hσ, X.dRSub_injective.eq_iff, matStable_iff_glSub]

lemma IsSub.stable_jump (hs : X.IsSub S) {σ : GalC} (hσ : Fixes σ K) :
    MatStable (X.jump σ).val S :=
  (definedOver_dRSub_iff (hs.defined.of_rat K)).mp hs.defined_dR σ hσ

lemma IsSub.stable_gen (hs : X.IsSub S) (i : Gen K I) :
    MatStable (X.gen i).val S := by
  cases i with
  | inl i => exact hs.stable i
  | inr σ => exact hs.stable_jump σ.property

lemma isSub_iff_gen :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ i, MatStable (X.gen i).val S :=
  ⟨fun h => ⟨h.defined, h.stable_gen⟩,
    fun ⟨hd, h⟩ =>
      ⟨hd, (definedOver_dRSub_iff (hd.of_rat K)).mpr (fun σ hσ => h (.inr ⟨σ, hσ⟩)),
        fun i => h (.inl i)⟩⟩

lemma IsSub.of_gen {U : RSys L J n} (h : U.IsSub S)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j) : X.IsSub S := by
  refine isSub_iff_gen.mpr ⟨h.defined, fun i => ?_⟩
  obtain ⟨j, hj⟩ := h' i
  rw [hj]
  exact h.stable_gen j

lemma IsSub.of_reads {U : RSys L J n} (h : U.IsSub S)
    {r : Gen K I → J} (hX : Reads r U X) : X.IsSub S :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm⟩

/-! ## Operations -/

lemma isSub_top (X : RSys K I n) : X.IsSub ⊤ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_top, fun _ => matStable_top⟩

lemma isSub_bot (X : RSys K I n) : X.IsSub ⊥ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_bot, fun _ => matStable_bot⟩

namespace IsSub

lemma sup {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊔ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_sup h'.defined,
    fun j => (h.stable_gen j).sup (h'.stable_gen j)⟩

lemma iSup {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨆ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iSup fun i => (h i).defined,
    fun j => MatStable.iSup fun i => (h i).stable_gen j⟩

lemma inf {U : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (h' : X.IsSub U) :
    X.IsSub (S ⊓ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_inf h'.defined,
    fun j => (h.stable_gen j).inf (h'.stable_gen j)⟩

lemma iInf {ι : Sort*} {U : ι → Submodule ℂ (n → ℂ)} (h : ∀ i, X.IsSub (U i)) :
    X.IsSub (⨅ i, U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iInf fun i => (h i).defined,
    fun j => MatStable.iInf fun i => (h i).stable_gen j⟩

lemma map (h : X.IsSub S) (hf : X.IsHom Y f) :
    Y.IsSub (S.map f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_map hf.rat,
    fun i => (h.stable_gen i).map (hf.gen_comm i)⟩

lemma comap (h : Y.IsSub T) (hf : X.IsHom Y f) :
    X.IsSub (T.comap f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_comap hf.rat,
    fun i => (h.stable_gen i).comap (hf.gen_comm i)⟩

lemma dual (h : X.IsSub S) : X.dual.IsSub (dotPerp S) := by
  refine isSub_iff_gen.mpr ⟨h.defined.dotPerp, fun i => ?_⟩
  rw [dual_gen]
  exact (h.stable_gen i).dotPerp_dual

end IsSub

lemma isSub_dual_iff : X.dual.IsSub (dotPerp S) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, IsSub.dual⟩
  rw [← dotPerp_dotPerp S]
  exact h.dual

lemma IsHom.range (hf : X.IsHom Y f) : Y.IsSub f.mulVecLin.range := by
  rw [← Submodule.map_top]
  exact X.isSub_top.map hf

lemma IsHom.ker (hf : X.IsHom Y f) : X.IsSub f.mulVecLin.ker := by
  rw [← Submodule.comap_bot]
  exact Y.isSub_bot.comap hf

lemma IsHom.isSub_map_iff (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    Y.IsSub (S.map f.mulVecLin) ↔ X.IsSub S := by
  refine ⟨fun h => ?_, fun h => h.map hf⟩
  rw [← Submodule.comap_map_eq_of_injective (f := f.mulVecLin) hi S]
  exact h.comap hf

lemma IsHom.isSub_comap_iff (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    X.IsSub (T.comap f.mulVecLin) ↔ Y.IsSub T := by
  refine ⟨fun h => ?_, fun h => h.comap hf⟩
  rw [← Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs T]
  exact h.map hf

/-! ## Induced systems -/

/-- To construct a subobject of Y with prescribed inclusion matrices. -/
lemma exists_mono_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hi : Injective f.mulVec) (hi' : Injective d.mulVec)
    (hd : Y.dRSub f.mulVecLin.range = d.mulVecLin.range)
    (h : ∀ i, MatStable (Y.T i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_range (b := Y.P) hi hi' hd
  choose T hT using fun i => (h i).lift_gl hi
  let X : RSys K I n := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨X, ⟨hr, he.symm ▸ hr', hT⟩, he⟩

/-- To construct a quotient object of X with prescribed matrices. -/
lemma exists_epi_dR {d : Matrix m n ℂ}
    (hr : IsRationalPoint ℚ f) (hr' : IsRationalPoint K d)
    (hs : Surjective f.mulVec) (hs' : Surjective d.mulVec)
    (hd : X.dRSub f.mulVecLin.ker = d.mulVecLin.ker)
    (h : ∀ i, MatStable (X.T i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f ∧ X.dR Y f = d := by
  obtain ⟨P, hP⟩ := exists_msq_of_glSub_ker (a := X.P) hs hs' hd
  choose T hT using fun i => (h i).desc_gl hs
  let Y : RSys K I m := ⟨P, T⟩
  have he := (X.dR_eq_iff Y).mpr hP
  exact ⟨Y, ⟨hr, he.symm ▸ hr', hT⟩, he⟩

namespace IsSub

lemma exists_domain (h : Y.IsSub f.mulVecLin.range)
    (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec) :
    ∃ X : RSys K I n, X.IsHom Y f := by
  have hd : finrank ℂ (Y.dRSub f.mulVecLin.range) = Fintype.card n :=
    (Y.finrank_dRSub _).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨d, hr', hi', he⟩ := h.defined_dR.exists_minj_range hd
  obtain ⟨X, hX, _⟩ := exists_mono_dR hr hr' hi hi' he.symm h.stable
  exact ⟨X, hX⟩

lemma exists_codomain (h : X.IsSub f.mulVecLin.ker)
    (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec) :
    ∃ Y : RSys K I m, X.IsHom Y f := by
  have h' := h.dual
  rw [dotPerp_ker] at h'
  obtain ⟨Y, hY⟩ := h'.exists_domain hr.transpose (minj_transpose.mpr hs)
  exact ⟨Y.dual, hY.dual⟩

lemma exists_mono_of_card (h : X.IsSub S) (hd : finrank ℂ S = Fintype.card m) :
    ∃ (Y : RSys K I m) (i : Matrix n m ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S := by
  obtain ⟨i, hr, hi, rfl⟩ := h.defined.exists_minj_range hd
  obtain ⟨Y, hY⟩ := h.exists_domain hr hi
  exact ⟨Y, i, hY, hi, rfl⟩

lemma exists_epi_of_card (h : X.IsSub S) (hd : finrank ℂ (dotPerp S) = Fintype.card m) :
    ∃ (Y : RSys K I m) (p : Matrix m n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S := by
  obtain ⟨p, hr, hs, rfl⟩ := h.defined.exists_msurj_ker hd
  obtain ⟨Y, hY⟩ := h.exists_codomain hr hs
  exact ⟨Y, p, hY, hs, rfl⟩

lemma exists_mono (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (i : Matrix n u ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S :=
  ⟨.of _, h.exists_mono_of_card (Fintype.card_fin _).symm⟩

lemma exists_epi (h : X.IsSub S) :
    ∃ (u : FI) (Y : RSys K I u) (p : Matrix u n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S :=
  ⟨.of _, h.exists_epi_of_card (Fintype.card_fin _).symm⟩

end IsSub

lemma exists_mono_gen (hr : IsRationalPoint ℚ f) (hi : Injective f.mulVec)
    (h : ∀ i, MatStable (Y.gen i).val f.mulVecLin.range) :
    ∃ X : RSys K I n, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_range, h⟩).exists_domain hr hi

lemma exists_epi_gen (hr : IsRationalPoint ℚ f) (hs : Surjective f.mulVec)
    (h : ∀ i, MatStable (X.gen i).val f.mulVecLin.ker) :
    ∃ Y : RSys K I m, X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_ker, h⟩).exists_codomain hr hs

lemma IsHom.exists_kernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ Exact i.mulVec f.mulVec := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.ker.exists_mono
  exact ⟨u, V, i, hi, hi', mat_exact_iff.mpr he.symm⟩

lemma IsHom.exists_cokernel (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u m ℂ),
      Y.IsHom V p ∧ Surjective p.mulVec ∧ Exact f.mulVec p.mulVec := by
  obtain ⟨u, V, p, hp, hp', he⟩ := hf.range.exists_epi
  exact ⟨u, V, p, hp, hp', mat_exact_iff.mpr he⟩

/-- Image factorization. -/
lemma IsHom.exists_factor (hf : X.IsHom Y f) :
    ∃ (u : FI) (V : RSys K I u) (p : Matrix u n ℂ) (i : Matrix m u ℂ),
      X.IsHom V p ∧ Surjective p.mulVec ∧ V.IsHom Y i ∧ Injective i.mulVec ∧ i * p = f := by
  obtain ⟨u, V, i, hi, hi', he⟩ := hf.range.exists_mono
  obtain ⟨p, hp, rfl⟩ := hi.lift hi' hf he.ge
  refine ⟨u, V, p, i, hp, ?_, hi, hi', rfl⟩
  intro v
  obtain ⟨w, hw⟩ := he.le (show i *ᵥ v ∈ i.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi' ((mulVec_mulVec ..).trans hw)⟩

/-! ## Stable flags -/

variable {i : Matrix n m ℂ} {q : Matrix l m ℂ}

/-- A flag defines a subquotient. -/
lemma exists_roof
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : X.IsSub i.mulVecLin.range)
    (h2 : X.IsSub (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q := by
  obtain ⟨Y, hY⟩ := h1.exists_domain hir hi
  obtain ⟨Z, hZ⟩ := ((hY.isSub_map_iff hi).mp h2).exists_codomain hqr hq
  exact ⟨Y, Z, hY, hZ⟩

lemma exists_roof_gen
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ j, MatStable (X.gen j).val i.mulVecLin.range)
    (h2 : ∀ j, MatStable (X.gen j).val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof hir hi hqr hq
    (isSub_iff_gen.mpr ⟨hir.definedOver_range, h1⟩)
    (isSub_iff_gen.mpr ⟨hqr.definedOver_ker.mat_map hir, h2⟩)

lemma exists_roof_group
    (hir : IsRationalPoint ℚ i) (hi : Injective i.mulVec)
    (hqr : IsRationalPoint ℚ q) (hq : Surjective q.mulVec)
    (h1 : ∀ g ∈ X.group, MatStable g.val i.mulVecLin.range)
    (h2 : ∀ g ∈ X.group, MatStable g.val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y : RSys K I m) (Z : RSys K I l), Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof_gen hir hi hqr hq (fun j => h1 _ (X.gen_mem_group j)) (fun j => h2 _ (X.gen_mem_group j))

end OAI.NumberTheory.Transcendence.Groups.RSys
