module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Morphisms of systems

* `dR_comm`, `dR_eq_iff` and other lemmas about translating matrices.
* `isHom_iff_gen`: characterized by intertwining the generators.
* Operations on morphisms.
* Cancellation by mono/epi.
* `Subquotient.of_mono`, `GeneratedBy.of_epi`, etc.; isomorphism.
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


/-! ## Transport of matrices -/

lemma dR_eq_iff {f d : Matrix m n ℂ} :
    X.dR Y f = d ↔ d * X.P.val = Y.P.val * f := by
  rw [dR, gl_mul_inv_eq, eq_comm]

lemma dR_comm (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f :=
  (X.dR_eq_iff Y).mp rfl

lemma dR_comm_inv (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f :=
  msq_inv (X.dR_comm Y f)

lemma dR_add (f g : Matrix m n ℂ) :
    X.dR Y (f + g) = X.dR Y f + X.dR Y g := by
  simp only [dR, Matrix.mul_add, Matrix.add_mul]

lemma dR_smul (c : ℂ) (f : Matrix m n ℂ) :
    X.dR Y (c • f) = c • X.dR Y f := by
  simp only [dR, Matrix.mul_smul, Matrix.smul_mul]

/-- Transport to the de Rham side. -/
def dREquiv : Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun := X.dR Y
  map_add' := X.dR_add Y
  map_smul' := X.dR_smul Y
  invFun := fun d => (Y.P⁻¹).val * (d * X.P.val)
  left_inv f := by simp only [dR_comm, gl_inv_mul_cancel_left]
  right_inv d := by simp only [dR_eq_iff, gl_mul_inv_cancel_left]

lemma dR_injective : Injective (X.dR Y) := (X.dREquiv Y).injective

lemma dR_surjective : Surjective (X.dR Y) := (X.dREquiv Y).surjective

@[simp]
lemma dR_zero : X.dR Y 0 = 0 := map_zero (X.dREquiv Y)

lemma dR_neg (f : Matrix m n ℂ) : X.dR Y (-f) = -X.dR Y f :=
  map_neg (X.dREquiv Y) f

lemma dR_sub (f g : Matrix m n ℂ) :
    X.dR Y (f - g) = X.dR Y f - X.dR Y g :=
  map_sub (X.dREquiv Y) f g

@[simp]
lemma dR_one : X.dR X 1 = 1 :=
  (X.dR_eq_iff X).mpr (msq_id _)

lemma dR_mul (g : Matrix l m ℂ) (f : Matrix m n ℂ) :
    X.dR Z (g * f) = Y.dR Z g * X.dR Y f :=
  (X.dR_eq_iff Z).mpr (msq_comp (Y.dR_comm Z g) (X.dR_comm Y f))

lemma minj_dR {f : Matrix m n ℂ} :
    Injective (X.dR Y f).mulVec ↔ Injective f.mulVec := by
  rw [dR, minj_mul_iff_left (mbij_gl _), minj_mul_iff_right (minj_gl _)]

lemma msurj_dR {f : Matrix m n ℂ} :
    Surjective (X.dR Y f).mulVec ↔ Surjective f.mulVec := by
  rw [dR, msurj_mul_iff_left (msurj_gl _), msurj_mul_iff_right (mbij_gl _)]

lemma mbij_dR {f : Matrix m n ℂ} :
    Bijective (X.dR Y f).mulVec ↔ Bijective f.mulVec :=
  and_congr (X.minj_dR Y) (X.msurj_dR Y)

lemma exact_dR {f : Matrix m n ℂ} {g : Matrix l m ℂ} :
    Exact (X.dR Y f).mulVec (Y.dR Z g).mulVec ↔ Exact f.mulVec g.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← msq_glSub_range (X.dR_comm Y f),
    ← msq_glSub_ker (Y.dR_comm Z g), EmbeddingLike.apply_eq_iff_eq]

lemma dR_fromRows (f : Matrix m n ℂ) (g : Matrix l n ℂ) :
    X.dR (Y.sum Z) (fromRows f g) = fromRows (X.dR Y f) (X.dR Z g) :=
  (X.dR_eq_iff _).mpr (msq_fromRows (X.dR_comm Y f) (X.dR_comm Z g))

lemma dR_fromCols (f : Matrix l n ℂ) (g : Matrix l m ℂ) :
    (X.sum Y).dR Z (fromCols f g) = fromCols (X.dR Z f) (Y.dR Z g) :=
  (dR_eq_iff _ _).mpr (msq_fromCols (X.dR_comm Z f) (Y.dR_comm Z g))

lemma dR_fromBlocks (a : Matrix l n ℂ) (b : Matrix l m ℂ)
    (c : Matrix p n ℂ) (d : Matrix p m ℂ) :
    (X.sum Y).dR (Z.sum W) (fromBlocks a b c d) =
      fromBlocks (X.dR Z a) (Y.dR Z b) (X.dR W c) (Y.dR W d) := by
  rw [← fromRows_fromCols_eq_fromBlocks, dR_fromRows, dR_fromCols, dR_fromCols,
    fromRows_fromCols_eq_fromBlocks]

lemma dR_tens (f : Matrix m n ℂ) (g : Matrix p l ℂ) :
    (X.tens Z).dR (Y.tens W) (f ⊗ₖ g) = X.dR Y f ⊗ₖ Z.dR W g :=
  (dR_eq_iff _ _).mpr (msq_tens (X.dR_comm Y f) (Z.dR_comm W g))

lemma dR_dual (f : Matrix m n ℂ) :
    Y.dual.dR X.dual fᵀ = (X.dR Y f)ᵀ :=
  (dR_eq_iff _ _).mpr (msq_dual (X.dR_comm Y f))

lemma dR_changeFrames (b d : GL n ℂ) :
    X.dR (X.changeFrames b d) b.val = d.val := by
  rw [dR_eq_iff, changeFrames_P, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]

lemma twist_dR_eq_iff (σ : GalC) (f : Matrix m n ℂ) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * twist σ f := by
  let d := X.dR Y f
  have h : twist σ d * (twist σ X.P).val = (twist σ Y.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm Y f)
  constructor
  · intro he
    change twist σ d = d at he
    rw [he] at h
    exact msq_mul (X.dR_comm_inv Y f) h
  · intro he
    apply mat_cancel_right (msurj_gl (twist σ X.P))
    refine h.trans (Eq.symm ?_)
    rw [← P_mul_jump, ← P_mul_jump, Units.val_mul, Units.val_mul]
    exact msq_mul (X.dR_comm Y f) he

variable {X Y Z W} {f : Matrix m n ℂ}

lemma twist_dR_eq_iff_of_rat (hr : IsRationalPoint ℚ f) (σ : GalC) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * f := by
  rw [twist_dR_eq_iff, hr σ (.rat σ)]

lemma IsHom.jump_comm (h : X.IsHom Y f) {σ : GalC} (hσ : Fixes σ K) :
    f * (X.jump σ).val = (Y.jump σ).val * f :=
  (twist_dR_eq_iff_of_rat h.rat σ).mp (h.rat_dR σ hσ)

lemma IsHom.gen_comm (h : X.IsHom Y f) (i : Gen K I) :
    f * (X.gen i).val = (Y.gen i).val * f := by
  cases i with
  | inl i => exact h.comm i
  | inr σ => exact h.jump_comm σ.property

lemma isHom_iff_gen :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.gen i).val = (Y.gen i).val * f :=
  ⟨fun h => ⟨h.rat, h.gen_comm⟩,
    fun ⟨hr, h⟩ => ⟨hr, fun σ hσ => (twist_dR_eq_iff_of_rat hr σ).mpr (h (.inr ⟨σ, hσ⟩)),
      fun i => h (.inl i)⟩⟩

lemma IsHom.of_gen {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.IsHom Y f := by
  rw [isHom_iff_gen]
  refine ⟨h.rat, fun i => ?_⟩
  obtain ⟨j, hX, hY⟩ := h' i
  rw [hX, hY]
  exact h.gen_comm j

lemma IsHom.of_reads {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f) {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.IsHom Y f :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm, (hY.read i).symm⟩

/-! ## Operations on morphisms -/

lemma isHom_zero (X : RSys K I n) (Y : RSys K I m) : X.IsHom Y 0 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_zero, fun _ => msq_zero ..⟩

lemma isHom_id (X : RSys K I n) : X.IsHom X 1 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_one, fun _ => msq_id _⟩

lemma isHom_id_iff {U : RSys K I n} :
    X.IsHom U 1 ↔ ∀ i, X.gen i = U.gen i := by
  simp only [isHom_iff_gen, isRationalPoint_one, true_and, Matrix.one_mul, Matrix.mul_one,
    Units.ext_iff]

lemma isHom_trivialSys_iff :
    (trivialSys K I n).IsHom (trivialSys K I m) f ↔ IsRationalPoint ℚ f := by
  simp [isHom_iff_gen]

namespace IsHom

lemma comp {g : Matrix l m ℂ} (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z (g * f) :=
  isHom_iff_gen.mpr ⟨hg.rat.mat_mul hf.rat,
    fun i => msq_comp (hg.gen_comm i) (hf.gen_comm i)⟩

lemma add {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f + g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.add hg.rat, fun i => ?_⟩
  rw [Matrix.add_mul, hf.gen_comm, hg.gen_comm, Matrix.mul_add]

lemma csmul (hf : X.IsHom Y f) {c : ℂ} (hc : IsRationalPoint ℚ c) :
    X.IsHom Y (c • f) := by
  rw [isHom_iff_gen]
  refine ⟨hc.csmul hf.rat, fun i => ?_⟩
  rw [Matrix.smul_mul, hf.gen_comm, Matrix.mul_smul]

lemma smul (hf : X.IsHom Y f) (q : ℚ) : X.IsHom Y (q • f) := by
  rw [← algebraMap_smul ℂ q f]
  exact hf.csmul (isRationalPoint_algebraMap _)

end IsHom

variable (X Y) in
/-- Hom space. -/
def homSpace : Submodule ℚ (Matrix m n ℂ) where
  carrier := {f | X.IsHom Y f}
  zero_mem' := X.isHom_zero Y
  add_mem' := IsHom.add
  smul_mem' q _ h := IsHom.smul h q

lemma mem_homSpace : f ∈ X.homSpace Y ↔ X.IsHom Y f := .rfl

namespace IsHom

lemma neg (hf : X.IsHom Y f) : X.IsHom Y (-f) :=
  (X.homSpace Y).neg_mem hf

lemma sub {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  (X.homSpace Y).sub_mem hf hg

lemma finsetSum {ι : Type*} {s : Finset ι} {g : ι → Matrix m n ℂ}
    (h : ∀ i ∈ s, X.IsHom Y (g i)) : X.IsHom Y (∑ i ∈ s, g i) :=
  (X.homSpace Y).sum_mem h

lemma fromRows {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Z g) :
    X.IsHom (Y.sum Z) (fromRows f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromRows hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromRows (hf.gen_comm i) (hg.gen_comm i)

lemma fromCols {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom Y g) :
    (X.sum Z).IsHom Y (fromCols f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromCols hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromCols (hf.gen_comm i) (hg.gen_comm i)

lemma fromBlocks {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ}
    (ha : X.IsHom Z a) (hb : Y.IsHom Z b) (hc : X.IsHom W c) (hd : Y.IsHom W d) :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)

lemma sum {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.sum Z).IsHom (Y.sum W) (Matrix.fromBlocks f 0 0 g) :=
  hf.fromBlocks (isHom_zero ..) (isHom_zero ..) hg

lemma tens {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.tens Z).IsHom (Y.tens W) (f ⊗ₖ g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.kronecker hg.rat, fun i => ?_⟩
  rw [tens_gen, tens_gen, glTens_val, glTens_val]
  exact msq_tens (hf.gen_comm i) (hg.gen_comm i)

lemma dual (hf : X.IsHom Y f) : Y.dual.IsHom X.dual fᵀ := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.transpose, fun i => ?_⟩
  rw [dual_gen, dual_gen]
  exact msq_dual (hf.gen_comm i)

end IsHom

lemma isHom_dual_iff : Y.dual.IsHom X.dual fᵀ ↔ X.IsHom Y f :=
  ⟨fun h => h.dual, fun h => h.dual⟩

lemma isHom_changeFrames_iff (b d : GL n ℂ) :
    X.IsHom (X.changeFrames b d) b.val ↔
      IsRationalPoint ℚ b ∧ IsRationalPoint K d := by
  rw [isRationalPoint_gl_iff, isRationalPoint_gl_iff, ← dR_changeFrames X b d]
  refine ⟨fun h => ⟨h.rat, h.rat_dR⟩, fun h => ⟨h.1, h.2, fun i => ?_⟩⟩
  rw [changeFrames_T, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]

lemma isHom_changeFrames {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) :
    X.IsHom (X.changeFrames b d) b.val :=
  (isHom_changeFrames_iff ..).mpr ⟨hb, hd⟩

/-- Any morphism given by an invertible matrix is a change of frames. -/
lemma IsHom.exists_changeFrames {U : RSys K I n} {b : GL n ℂ}
    (h : X.IsHom U b.val) :
    ∃ d, IsRationalPoint K d ∧ U = X.changeFrames b d := by
  let d := U.P * b * X.P⁻¹
  refine ⟨d, isRationalPoint_gl_iff.mpr h.rat_dR, RSys.ext ?_ (funext fun i => ?_)⟩
  · rw [changeFrames_P]
    exact (show U.P * b * X.P⁻¹ * X.P * b⁻¹ = U.P by
      rw [inv_mul_cancel_right, mul_inv_cancel_right]).symm
  · rw [changeFrames_T, Units.ext_iff, Units.val_mul, Units.val_mul, h.comm,
      gl_mul_inv_cancel_right]

/-! ## Cancellation by mono or epi -/

namespace IsHom

lemma cancel_left {g : Matrix l m ℂ} (hg : Y.IsHom Z g)
    (hi : Injective g.mulVec) (h : X.IsHom Z (g * f)) :
    X.IsHom Y f :=
  isHom_iff_gen.mpr
    ⟨hg.rat.mat_cancel_left hi h.rat,
      fun i => msq_cancel_left (hg.gen_comm i) hi (h.gen_comm i)⟩

lemma cancel_right {g : Matrix l m ℂ} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) (h : X.IsHom Z (g * f)) :
    Y.IsHom Z g :=
  isHom_iff_gen.mpr
    ⟨hf.rat.mat_cancel_right hs h.rat,
      fun i => msq_cancel_right (hf.gen_comm i) hs (h.gen_comm i)⟩

lemma exists_inverse (hf : X.IsHom Y f) (hb : Bijective f.mulVec) :
    ∃ g : Matrix n m ℂ, Y.IsHom X g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨g, h1, h2⟩ := exists_mat_inverse hb
  exact ⟨g, hf.cancel_left hb.1 (h2.symm ▸ Y.isHom_id), h1, h2⟩

lemma inv {U : RSys K I n} {b : GL n ℂ} (h : X.IsHom U b.val) :
    U.IsHom X (b⁻¹).val :=
  h.cancel_left (minj_gl _) (by rw [Units.mul_inv]; exact U.isHom_id)

lemma lift {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hg : Z.IsHom Y g) (h : g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r : Matrix n l ℂ, Z.IsHom X r ∧ f * r = g := by
  obtain ⟨r, rfl⟩ := mat_range_lift h
  exact ⟨r, hf.cancel_left hi hg, rfl⟩

lemma desc {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hs : Surjective f.mulVec)
    (hg : X.IsHom Z g) (h : f.mulVecLin.ker ≤ g.mulVecLin.ker) :
    ∃ r : Matrix l m ℂ, Y.IsHom Z r ∧ r * f = g := by
  obtain ⟨r, rfl⟩ := mat_ker_desc hs h
  exact ⟨r, hf.cancel_right hs hg, rfl⟩

end IsHom

lemma Subquotient.of_mono_epi {p : Matrix l n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hp : X.IsHom Z p) (hs : Surjective p.mulVec) :
    Z.Subquotient Y :=
  ⟨.of n, X, f, p, hf, hi, hp, hs⟩

lemma Subquotient.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Subquotient Y :=
  .of_mono_epi hf hi X.isHom_id msurj_one

lemma Subquotient.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Subquotient X :=
  .of_mono_epi X.isHom_id minj_one hf hs

lemma Subquotient.refl (X : RSys K I n) : X.Subquotient X :=
  .of_mono X.isHom_id minj_one

lemma Subquotient.generatedBy (h : X.Subquotient Y) : X.GeneratedBy Y :=
  ⟨.x, h⟩

lemma GeneratedBy.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.GeneratedBy Y :=
  (Subquotient.of_mono hf hi).generatedBy

lemma GeneratedBy.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.GeneratedBy X :=
  (Subquotient.of_epi hf hs).generatedBy

lemma GeneratedBy.refl (X : RSys K I n) : X.GeneratedBy X :=
  (Subquotient.refl X).generatedBy

/-! ## Isomorphism -/

variable (X Y) in
/-- Isomorphism as a predicate. -/
def Isomorphic : Prop :=
  ∃ f : Matrix m n ℂ, X.IsHom Y f ∧ Bijective f.mulVec

lemma IsHom.isomorphic (hf : X.IsHom Y f) (hb : Bijective f.mulVec) : X.Isomorphic Y :=
  ⟨f, hf, hb⟩

namespace Isomorphic

lemma refl (X : RSys K I n) : X.Isomorphic X := X.isHom_id.isomorphic mbij_one

lemma symm (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, h1, h2⟩ := hf.exists_inverse hb
  exact hg.isomorphic ⟨minj_of_leftInverse h2, msurj_of_rightInverse h1⟩

lemma trans (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) : X.Isomorphic Z := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hg.comp hf).isomorphic (mbij_mul hg' hf')

lemma subquotient (h : X.Isomorphic Y) : X.Subquotient Y := by
  obtain ⟨_, hf, hb⟩ := h
  exact .of_mono hf hb.1

lemma gen_eq {U : RSys K I n} (h : ∀ i, X.gen i = U.gen i) :
    X.Isomorphic U :=
  (isHom_id_iff.mpr h).isomorphic mbij_one

lemma sum (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.sum Z).Isomorphic (Y.sum W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.sum hg).isomorphic (mbij_sum hf' hg')

lemma tens (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.tens Z).Isomorphic (Y.tens W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.tens hg).isomorphic (mbij_kronecker hf' hg')

lemma dual (h : X.Isomorphic Y) : X.dual.Isomorphic Y.dual := by
  obtain ⟨_, hf, hi, hs⟩ := h.symm
  exact hf.dual.isomorphic ⟨minj_transpose.mpr hs, msurj_transpose.mpr hi⟩

lemma eval (h : X.Isomorphic Y) (e : TensorExpr) :
    (X.eval e).Isomorphic (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact Isomorphic.refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual

end Isomorphic

lemma Subquotient.card_le (h : X.Subquotient Y) :
    Fintype.card n ≤ Fintype.card m := by
  obtain ⟨_, _, i, p, _, hi, _, hp⟩ := h
  rw [← (surjective_mulVec_iff_rank p).mp hp]
  refine p.rank_le_card_width.trans ?_
  rw [← (injective_mulVec_iff_rank i).mp hi]
  exact i.rank_le_card_height

lemma Subquotient.isomorphic (h : X.Subquotient Y)
    (hle : Fintype.card m ≤ Fintype.card n) :
    X.Isomorphic Y := by
  obtain ⟨u, V, i, p, hi, hi', hp, hp'⟩ := h
  have h1 := (Subquotient.of_mono hi hi').card_le
  have h2 := (Subquotient.of_epi hp hp').card_le
  have his : Surjective i.mulVec :=
    (surjective_mulVec_iff_rank i).mpr (((injective_mulVec_iff_rank i).mp hi').trans
      (le_antisymm h1 (hle.trans h2)))
  have hpi : Injective p.mulVec :=
    (injective_mulVec_iff_rank p).mpr (((surjective_mulVec_iff_rank p).mp hp').trans
      (le_antisymm h2 (h1.trans hle)))
  exact (hp.isomorphic ⟨hpi, hp'⟩).symm.trans (hi.isomorphic ⟨hi', his⟩)

lemma Isomorphic.card_eq (h : X.Isomorphic Y) : Fintype.card n = Fintype.card m :=
  le_antisymm h.subquotient.card_le h.symm.subquotient.card_le

lemma isomorphic_iff_subquotient : X.Isomorphic Y ↔ X.Subquotient Y ∧ Y.Subquotient X :=
  ⟨fun h => ⟨h.subquotient, h.symm.subquotient⟩,
   fun h => h.1.isomorphic h.2.card_le⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
