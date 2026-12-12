module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

/-!
# Subquotients of systems

* `Subquotient.trans`, `Subquotient.of_epi_mono`: by a pullback construction.
* `Subquotient.sum`, `Subquotient.tens`, `Subquotient.dual`.
* Transfer between pairs of systems (even with different index types and base fields).
  All one needs to transfer is subobjects on the direct sum. Variants include
  `Subquotient.of_gen`, `Subquotient.of_reads`.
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

variable {X Y Z W}

/-! ## Pullback -/

/-- Given X→Z epi, Y→Z mono, construct a roof completing it to a commutative square. -/
lemma exists_roof_of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ) (q : Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin := by
  obtain ⟨u, V, i, hiV, hii, he⟩ := (hg.range.comap hf).exists_mono
  have hr : (f * i).mulVecLin.range = g.mulVecLin.range := by
    rw [mat_range_mul, he, Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs]
  obtain ⟨q, hq, heq⟩ := hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u, V, i, q, hiV, hii, hq, ?_, heq.symm, he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w, hw⟩ := hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi ((mulVec_mulVec ..).trans hw)⟩

namespace Subquotient

lemma of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    Y.Subquotient X := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq', _⟩ := exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'

lemma trans (h : X.Subquotient Y) (h' : Y.Subquotient Z) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  obtain ⟨_, _, _, _, ha, ha', hb, hb'⟩ := of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')

/-! ## Tensor operations -/

lemma sum (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')

lemma tens (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')

lemma dual (h : X.Subquotient Y) :
    X.dual.Subquotient Y.dual := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')

lemma eval (h : X.Subquotient Y) (e : TensorExpr) :
    (X.eval e).Subquotient (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual

end Subquotient

lemma subquotient_dual_iff : X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual, fun h => h.dual⟩

lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u : FI) (V : RSys K I u) (f : Matrix u m ℂ) (g : Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec := by
  constructor
  · intro h
    obtain ⟨u, V, i, q, hi, hi', hq, hq'⟩ := h.dual
    exact ⟨u, V.dual, iᵀ, qᵀ, hi.dual, msurj_transpose.mpr hi', hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_, _, _, _, hf, hf', hg, hg'⟩
    exact .of_epi_mono hf hf' hg hg'

lemma isomorphic_reindex (X : RSys K I n) (e : n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)

lemma Isomorphic.subquotient_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩

lemma subquotient_reindex_iff (e : n ≃ l) (d : m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm

/-! ## Relations -/

/-- X is a subquotient of Y iff there is a relation in Y⊕X which is a subobject,
on which the left projection is injective and the right projection surjective.
-/
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S, (Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤ := by
  constructor
  · rintro ⟨_, _, i, q, hi, hi', hq, hq'⟩
    refine ⟨_, (hi.fromRows hq).range, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ he
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul, matSnd_mul_rows, mat_range_eq_top]
      exact hq'
  · rintro ⟨S, h, h₁, h₂⟩
    obtain ⟨_, _, i, hi, hi', rfl⟩ := h.exists_mono
    rw [← mat_range_mul, mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)

namespace Subquotient

variable {U : RSys L J n} {V : RSys L J m}

/-- Transfer of generation data using only subobjects on the direct sum. -/
lemma transfer (h : U.Subquotient V)
    (h' : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    X.Subquotient Y := by
  obtain ⟨S, hS, h₁, h₂⟩ := subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S, h' S hS, h₁, h₂⟩

lemma of_gen (h : U.Subquotient V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y := by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, by rw [sum_gen, sum_gen, hx, hy]⟩

lemma of_reads (h : U.Subquotient V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)

end Subquotient

/-- Two matrices with a common source, jointly injective, are simultaneously morphisms
for some system on the source iff they are rational and the joint range is a subobject. -/
lemma exists_homs_iff {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    (hi : Injective (fromRows i q).mulVec) :
    (∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range := by
  constructor
  · rintro ⟨_, hi, hq⟩
    exact ⟨hi.rat, hq.rat, (hi.fromRows hq).range⟩
  · rintro ⟨ri, rq, h⟩
    obtain ⟨Z, hZ⟩ := h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z, isHom_fromRows_iff.mp hZ⟩

lemma transfer_roof {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    {U : RSys L J n} {V : RSys L J m} {R : RSys L J l}
    (hi : R.IsHom V i) (hi' : Injective i.mulVec) (hq : R.IsHom U q)
    (h : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    ∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q := by
  have hm : Injective (fromRows i q).mulVec :=
    minj_of_mul (A := matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat, hq.rat, h _ (hi.fromRows hq).range⟩

/-- The graph criterion. -/
lemma isHom_iff_graph {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1 : Matrix n n ℂ) f).mulVecLin.range := by
  refine ⟨fun h => (X.isHom_id.fromRows h).range, fun h => ?_⟩
  obtain ⟨_, R, i, hi, _, he⟩ := h.exists_mono
  let g := matFst n m ℂ * i
  have hg : R.IsHom X g := (X.isHom_matFst Y).comp hi
  have hs : Surjective g.mulVec := by
    dsimp only [g]
    rw [← mat_range_eq_top, mat_range_mul, he,
      ← mat_range_mul, matFst_mul_rows, mat_range_eq_top]
    exact msurj_one
  have hf : f * g = matSnd n m ℂ * i := by
    dsimp only [g]
    obtain ⟨j, rfl⟩ := mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ), ← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows, matSnd_mul_rows, Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi

end OAI.NumberTheory.Transcendence.Groups.RSys
