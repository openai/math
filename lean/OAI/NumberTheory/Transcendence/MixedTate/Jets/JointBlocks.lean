module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointBlockDefs

/-!
# Reindexed block matrices; products in Siegel coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open Exponential.Siegel Matrix Groups
open scoped Matrix.Norms.Elementwise

variable {I : Type} [DecidableEq I]

variable {m n p : I → Type} {M N P : Type}

variable {R S : Type}

/-! ### Matrix operations -/

section Rect
variable (d : (Σ i, m i) ≃ M) (e : (Σ i, n i) ≃ N)

lemma blocks_apply_eq [Zero R] (a : ∀ i, Matrix (m i) (n i) R) (i x y) :
    blocks d e a (d ⟨i,x⟩) (e ⟨i,y⟩) = a i x y := by
  simp [blocks, blockDiagonal'_apply_eq]

lemma blocks_apply_ne [Zero R] (a : ∀ i, Matrix (m i) (n i) R) {i j} (x y) (h : i ≠ j) :
    blocks d e a (d ⟨i,x⟩) (e ⟨j,y⟩) = 0 := by
  simpa [blocks] using blockDiagonal'_apply_ne a x y h

lemma blocks_injective [Zero R] : Function.Injective (blocks d e (R := R)) :=
  (reindex d e).injective.comp blockDiagonal'_injective

omit [DecidableEq I] in
lemma blocks_ext {z w : Matrix M N R}
    (same : ∀ i x y, z (d ⟨i,x⟩) (e ⟨i,y⟩) = w (d ⟨i,x⟩) (e ⟨i,y⟩))
    (off : ∀ i j x y, i ≠ j → z (d ⟨i,x⟩) (e ⟨j,y⟩) = w (d ⟨i,x⟩) (e ⟨j,y⟩)) : z = w := by
  ext x y
  obtain ⟨⟨i,x⟩,rfl⟩ := d.surjective x
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective y
  rcases eq_or_ne i j with rfl|h
  · exact same ..
  · exact off _ _ _ _ h

lemma transpose_blocks [Zero R] (a : ∀ i, Matrix (m i) (n i) R) :
    (blocks d e a)ᵀ = blocks e d (fun i => (a i)ᵀ) :=
  congrArg (reindex e d) (blockDiagonal'_transpose a)

lemma map_blocks [Zero R] [Zero S] (a : ∀ i, Matrix (m i) (n i) R)
    (f : R → S) (h : f 0 = 0) :
    (blocks d e a).map f = blocks d e (fun i => (a i).map f) :=
  congrArg (reindex d e) (blockDiagonal'_map _ _ h)

lemma blocks_zero [Zero R] : blocks d e (fun _ => 0) = (0 : Matrix M N R) :=
  congrArg (reindex d e) blockDiagonal'_zero

lemma add_blocks [AddZeroClass R] (a b : ∀ i, Matrix (m i) (n i) R) :
    blocks d e a + blocks d e b = blocks d e (fun i => a i + b i) :=
  congrArg (reindex d e) (blockDiagonal'_add a b).symm

lemma neg_blocks [AddGroup R] (a : ∀ i, Matrix (m i) (n i) R) :
    -blocks d e a = blocks d e (fun i => -a i) :=
  congrArg (reindex d e) (blockDiagonal'_neg a).symm

lemma sub_blocks [AddGroup R] (a b : ∀ i, Matrix (m i) (n i) R) :
    blocks d e a - blocks d e b = blocks d e (fun i => a i - b i) :=
  congrArg (reindex d e) (blockDiagonal'_sub a b).symm

lemma smul_blocks [Zero R] [SMulZeroClass S R] (c : S)
    (a : ∀ i, Matrix (m i) (n i) R) :
    c • blocks d e a = blocks d e (fun i => c • a i) :=
  congrArg (reindex d e) (blockDiagonal'_smul c a).symm

lemma mul_blocks [NonUnitalNonAssocSemiring R] [Fintype I]
    [∀ i, Fintype (n i)] [Fintype N]
    (f : (Σ i, p i) ≃ P) (a : ∀ i, Matrix (m i) (n i) R) (b : ∀ i, Matrix (n i) (p i) R) :
    blocks d e a * blocks e f b = blocks d f (fun i => a i * b i) := by
  rw [blocks, blocks, blocks, blockDiagonal'_mul, reindex_apply, reindex_apply,
    reindex_apply, submatrix_mul_equiv]

lemma block_one [Zero R] [One R] [∀ i, DecidableEq (n i)] [DecidableEq N] :
    block e (fun _ => 1) = (1 : Matrix N N R) := by
  change reindex e e (blockDiagonal' 1) = _
  rw [blockDiagonal'_one, reindex_apply, submatrix_one_equiv]

end Rect

variable [Fintype I]

section Rect
variable [∀ i, Fintype (n i)] [Fintype N]
variable (d : (Σ i, m i) ≃ M) (e : (Σ i, n i) ≃ N)

lemma row_blocks [NonUnitalNonAssocSemiring R]
    (a : ∀ i, Matrix (m i) (n i) R) (i x) (v : N → R) :
    ∑ y, blocks d e a (d ⟨i,x⟩) y * v y =
      ∑ y : n i, a i x y * v (e ⟨i,y⟩) := by
  rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [blocks_apply_eq]
  · intro j _ h; simp [blocks_apply_ne _ _ _ _ _ (Ne.symm h)]
  · simp

lemma mulVec_blocks [NonUnitalNonAssocSemiring R]
    (a : ∀ i, Matrix (m i) (n i) R) (v : N → R) (i x) :
    (blocks d e a *ᵥ v) (d ⟨i,x⟩) =
      (a i *ᵥ fun y => v (e ⟨i,y⟩)) x :=
  row_blocks d e a i x v

end Rect

section Unit

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [Fintype N] [DecidableEq N] (e : (Σ i, n i) ≃ N)
variable [CommRing R]

lemma val_blockGL (a : ∀ i, GL (n i) R) :
    (blockGL e a).val = block e (fun i => (a i).val) := rfl

lemma blockGL_injective : Function.Injective (blockGL e (R := R)) :=
  (glReindex e).injective.comp glBlock_injective

lemma isUnit_block (a : ∀ i, Matrix (n i) (n i) R) :
    IsUnit (block e a) ↔ ∀ i, IsUnit (a i) := by
  constructor
  · intro hu i
    let B := (block e a)⁻¹
    have h : block e a * B = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
    refine IsUnit.of_mul_eq_one
      (of fun x y => B (e ⟨i,x⟩) (e ⟨i,y⟩)) ?_
    ext x y
    calc
      _ = (block e a * B) (e ⟨i,x⟩) (e ⟨i,y⟩) :=
        (row_blocks e e a i x (fun z => B z (e ⟨i,y⟩))).symm
      _ = _ := by simp [h, one_apply]
  · intro hu
    exact ⟨blockGL e (fun i => (hu i).unit), rfl⟩

lemma inv_block (a : ∀ i, Matrix (n i) (n i) R) (h : ∀ i, IsUnit (a i)) :
    (block e a)⁻¹ = block e (fun i => (a i)⁻¹) := by
  apply inv_eq_left_inv
  rw [mul_blocks, ← block_one e]
  exact congrArg _ (funext (fun i =>
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (h i))))

end Unit

section Positive

variable [∀ i, Fintype (n i)] [Fintype N] (e : (Σ i, n i) ≃ N)

omit [Fintype I] [∀ i, Fintype (n i)] [Fintype N] in
lemma isSymm_block [Zero R] (a : ∀ i, Matrix (n i) (n i) R)
    (h : ∀ i, (a i).IsSymm) : (block e a).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_blocks]
  exact congrArg _ (funext h)

lemma posDef_block [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] [StarRing R]
    (a : ∀ i, Matrix (n i) (n i) R) (h : ∀ i, (a i).PosDef) : (block e a).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    exact (congrArg (reindex e e) (blockDiagonal'_conjTranspose a)).trans <|
      congrArg (block e) (funext (fun i => (h i).1))
  intro v hv
  let w i x := v (e ⟨i,x⟩)
  have : ∃ i, w i ≠ 0 := by
    by_contra! h'
    apply hv
    funext x
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective x
    exact congrFun (h' i) x
  obtain ⟨i,hi⟩ := this
  rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_sigma]
  simp only [block, mulVec_blocks]
  exact Finset.sum_pos'
    (fun j _ => (h j).posSemidef.dotProduct_mulVec_nonneg (w j))
    ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos hi⟩

end Positive

/-! ### Siegel blocks -/

variable (g : I → ℕ)

omit [DecidableEq I] in
lemma genus_eq_sum : genus g = ∑ i, g i := by simp [genus]

omit [DecidableEq I] in
lemma stdSym_left (i x) : stdSym g ⟨i,.inl x⟩ = .inl (std g ⟨i,x⟩) := rfl

omit [DecidableEq I] in
lemma stdSym_right (i x) : stdSym g ⟨i,.inr x⟩ = .inr (std g ⟨i,x⟩) := rfl

/-- Compatibility with the two-by-two block form on symplectic coordinates. -/
lemma block_fromBlocks [Zero R] (a b c d : ∀ i, Matrix (Fin (g i)) (Fin (g i)) R) :
    block (stdSym g) (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
      fromBlocks (block (std g) a) (block (std g) b)
        (block (std g) c) (block (std g) d) := by
  unfold block
  apply blocks_ext (stdSym g) (stdSym g)
  · intro i x y; rw [blocks_apply_eq]
    cases x <;> cases y <;> simp [stdSym_left, stdSym_right, blocks_apply_eq]
  · intro i j x y h; rw [blocks_apply_ne _ _ _ _ _ h]
    cases x <;> cases y <;> simp [stdSym_left, stdSym_right, blocks_apply_ne _ _ _ _ _ h]

lemma J_block (R : Type) [CommRing R] :
    J (Fin (genus g)) R =
      block (stdSym g) (fun i => J (Fin (g i)) R) := by
  rw [Matrix.J]
  conv_rhs => enter [2,i]; rw [Matrix.J]
  rw [block_fromBlocks, ← block_one (std g), neg_blocks, block_one]
  rw [show block (std g) (fun _ => (0 : Matrix _ _ R)) = 0 from blocks_zero _ _]

lemma valid_block (T : ∀ i, EndMat (g i)) (h : ∀ i, Valid (T i)) :
    Valid (block (stdSym g) T) := by
  constructor
  · rw [mul_blocks, ← block_one (stdSym g), neg_blocks]
    exact congrArg _ (funext fun i => (h i).1)
  · rw [J_block, mul_blocks]
    exact posDef_block _ _ (fun i => (h i).2)

lemma Y_tauSum (τ : ∀ i, Mat (g i)) :
    Y (tauSum τ) = block (std g) (fun i => Y (τ i)) :=
  map_blocks _ _ _ Complex.im rfl

lemma X_tauSum (τ : ∀ i, Mat (g i)) :
    X (tauSum τ) = block (std g) (fun i => X (τ i)) :=
  map_blocks _ _ _ Complex.re rfl

lemma isSiegel_tauSum (τ : ∀ i, Mat (g i)) (h : ∀ i, IsSiegel (τ i)) :
    IsSiegel (tauSum τ) := by
  refine ⟨isSymm_block _ τ (fun i => (h i).1), ?_⟩
  rw [Y_tauSum]
  exact posDef_block _ _ (fun i => (h i).2)

lemma C_tauSum (τ : ∀ i, Mat (g i)) (h : ∀ i, IsSiegel (τ i)) :
    C (tauSum τ) = block (stdSym g) (fun i => C (τ i)) := by
  unfold C
  rw [block_fromBlocks, Y_tauSum, X_tauSum,
    inv_block _ _ (fun i => (h i).2.isUnit), mul_blocks,
    mul_blocks, mul_blocks, neg_blocks, neg_blocks, sub_blocks]

lemma hMatrix_block (T : ∀ i, EndMat (g i)) (s : Deligne) :
    hMatrix (cx (block (stdSym g) T)) s =
      block (stdSym g) (fun i => hMatrix (cx (T i)) s) := by
  unfold hMatrix cx
  rw [map_blocks _ _ _ _ (by simp), ← block_one (stdSym g),
    smul_blocks, smul_blocks, add_blocks]

lemma symH_tauSum [Domains] (τ : ∀ i, Mat (g i)) (h : ∀ i, IsSiegel (τ i)) :
    symH (tauSum τ) = blockH (stdSym g) (fun i => symH (τ i)) := by
  funext s
  apply Units.ext
  rw [Domains.symH_val (isSiegel_tauSum _ τ h), C_tauSum _ τ h, hMatrix_block,
    blockH, val_blockGL]
  exact congrArg _ (funext fun i => (Domains.symH_val (h i) s).symm)

/-! ### Regularity and rationality -/

section Rect
variable (d : (Σ i, m i) ≃ M) (e : (Σ i, n i) ≃ N)
omit [Fintype I]

/-- Extract diagonal blocks. -/
def diagParts (z : Matrix M N R) (i : I) : Matrix (m i) (n i) R :=
  z.submatrix (fun x => d ⟨i,x⟩) (fun y => e ⟨i,y⟩)

lemma diagParts_blocks [Zero R] (a : ∀ i, Matrix (m i) (n i) R) :
    diagParts d e (blocks d e a) = a :=
  funext fun _ => Matrix.ext (fun _ _ => blocks_apply_eq ..)

omit [DecidableEq I] in
lemma regular_diagParts [Preaffine R] : Regular (diagParts d e (R := R)) :=
  regular_pi fun i => regular_matrix fun x y => regular_id.matrix_apply (d ⟨i,x⟩) (e ⟨i,y⟩)

lemma regular_blocks [Zero R] [Preaffine R] :
    Regular (blocks d e (R := R)) := by
  apply regular_matrix
  intro x y
  obtain ⟨⟨i,x⟩,rfl⟩ := d.surjective x
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective y
  rcases eq_or_ne i j with rfl|h
  · simpa only [blocks_apply_eq] using (regular_apply i).matrix_apply x y
  · simp_rw [blocks_apply_ne _ _ _ _ _ h]
    exact regular_const

lemma zInducing_blocks [Zero R] [Preaffine R] :
    ZInducing (blocks d e (R := R)) := by
  refine ZInducing.of_comp ?_ (regular_blocks d e) (regular_diagParts d e)
  rw [show diagParts d e ∘ blocks d e (R := R) = id from funext (diagParts_blocks d e)]
  exact zInducing_id

lemma twist_blocks [HasSigma R] [AddMonoid R] [TwistAdd R] (σ : GalC)
    (a : ∀ i, Matrix (m i) (n i) R) :
    twist σ (blocks d e a) = blocks d e (twist σ a) :=
  map_blocks d e a (twist σ) (twist_zero σ)

omit [DecidableEq I] in
lemma continuous_diagParts [TopologicalSpace R] : Continuous (diagParts d e (R := R)) := by
  apply continuous_pi; intro i
  exact continuous_id.matrix_submatrix _ _

end Rect

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [Fintype N] [DecidableEq N] (e : (Σ i, n i) ≃ N)

lemma regular_blockGL : Regular (blockGL e (R := ℂ)) := by
  rw [regular_units_iff]
  simp only [val_blockGL, ← map_inv]
  exact ⟨(regular_blocks e e).comp (regular_pi fun i => (regular_apply i).units_val),
    (regular_blocks e e).comp (regular_pi fun i => (regular_apply i).inv.units_val)⟩

lemma map_blockGL [CommRing R] [CommRing S] (f : R →+* S)
    (a : ∀ i, GL (n i) R) :
    GeneralLinearGroup.map f (blockGL e a) =
      blockGL e (fun i => GeneralLinearGroup.map f (a i)) := by
  exact (map_glReindex f e _).trans (congrArg (glReindex e) (map_glBlock f a))

lemma twist_blockGL (σ : GalC) (a : ∀ i, GL (n i) ℂ) :
    twist σ (blockGL e a) = blockGL e (twist σ a) :=
  map_blockGL e σ.toRingHom a

lemma equivariant_blockGL (K : Type) [Field K] [Algebra K ℂ] :
    EquivariantOver K (blockGL e (R := ℂ)) :=
  fun _ _ => twist_blockGL e _

variable [CommRing R] [TopologicalSpace R]

lemma continuous_blockGL : Continuous (blockGL e (R := R)) :=
  (continuous_glReindex e).comp continuous_glBlock

lemma continuous_of_blockGL {X : Type} [TopologicalSpace X]
    {a : X → ∀ i, GL (n i) R} (h : Continuous (fun x => blockGL e (a x))) :
    Continuous a := by
  obtain ⟨hu,hv⟩ := Units.continuous_iff.mp h
  simp only [Function.comp_def, ← map_inv, val_blockGL] at hu hv
  have hu' := (continuous_diagParts e e).comp hu
  have hv' := (continuous_diagParts e e).comp hv
  simp only [Function.comp_def, block, diagParts_blocks] at hu' hv'
  exact continuous_pi fun i =>
    Units.continuous_iff.mpr ⟨(continuous_apply i).comp hu', (continuous_apply i).comp hv'⟩

lemma isRationalPoint_blockGL {K : Type} [Field K] [Algebra K ℂ]
    {a : ∀ i, GL (n i) ℂ} :
    IsRationalPoint K (blockGL e a) ↔ ∀ i, IsRationalPoint K (a i) := by
  rw [← isRationalPoint_pi_iff]
  simp only [IsRationalPoint, twist_blockGL, (blockGL_injective e).eq_iff]

/-! ### Matrix group projections -/

variable (G : ∀ i, Subgroup (GL (n i) ℂ))

lemma mem_blockGroup (x : GL N ℂ) :
    x ∈ blockGroup e G ↔ ∃ a, (∀ i, a i ∈ G i) ∧ blockGL e a = x := by
  simp [blockGroup, Subgroup.mem_map, Subgroup.mem_pi]

lemma blockGL_mem (a : ∀ i, GL (n i) ℂ) :
    blockGL e a ∈ blockGroup e G ↔ ∀ i, a i ∈ G i := by
  simp [mem_blockGroup, (blockGL_injective e).eq_iff]

/-- Standard isomorphism. -/
def blockEquiv : (∀ i, G i) ≃* blockGroup e G :=
  MulEquiv.ofBijective
    ({ toFun := fun a => ⟨blockGL e (fun i => (a i).val),
         (blockGL_mem e G _).mpr fun i => (a i).property⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
      : (∀ i, G i) →* blockGroup e G)
    ⟨by
      intro a b h
      have hab : (fun i => (a i).val) = fun i => (b i).val :=
        blockGL_injective e (congrArg Subtype.val h)
      exact funext fun i => Subtype.ext (congrFun hab i),
     by
      rintro ⟨x,hx⟩
      obtain ⟨a,ha,rfl⟩ := (mem_blockGroup e G _).mp hx
      exact ⟨fun i => ⟨a i, ha i⟩, rfl⟩⟩

lemma val_blockEquiv (a : ∀ i, G i) :
    (blockEquiv e G a).val = blockGL e (fun i => (a i).val) := rfl

def blockProj (i : I) : blockGroup e G →* GL (n i) ℂ :=
  (G i).subtype.comp ((Pi.evalMonoidHom (fun i => ↥(G i)) i).comp (blockEquiv e G).symm.toMonoidHom)

lemma blockProj_mem (i) (x : blockGroup e G) : blockProj e G i x ∈ G i :=
  ((blockEquiv e G).symm x i).property

lemma blockProj_blockEquiv (i) (a : ∀ i, G i) :
    blockProj e G i (blockEquiv e G a) = (a i).val :=
  congrArg (fun a : ∀ i, G i => (a i).val) ((blockEquiv e G).symm_apply_apply a)

lemma blockGL_blockProj (x : blockGroup e G) :
    blockGL e (fun i => blockProj e G i x) = x.val :=
  congrArg Subtype.val ((blockEquiv e G).apply_symm_apply x)

lemma blockProj_range (i) : (blockProj e G i).range = G i := by
  ext x
  constructor
  · rintro ⟨x,rfl⟩
    exact blockProj_mem ..
  · intro h
    exact ⟨blockEquiv e G (Pi.mulSingle i ⟨x,h⟩), by rw [blockProj_blockEquiv,
      Pi.mulSingle_eq_same]⟩

lemma regular_blockProj (i) : Regular (blockProj e G i) := by
  have h : Regular (fun x => (blockProj e G i x).val) := by
    have : Regular (fun x => diagParts e e
        (blockGL e (fun i => blockProj e G i x)).val i) := by
      simp only [blockGL_blockProj]
      exact (regular_apply i).comp ((regular_diagParts e e).comp regular_subtype_val.units_val)
    simpa only [val_blockGL, block, diagParts_blocks] using this
  rw [regular_units_iff]
  refine ⟨h, ?_⟩
  simp_rw [← map_inv]
  exact h.comp regular_inv

lemma rationalOn_blockProj (i) (K : Type) [Field K] [Algebra K ℂ] :
    RationalOn K (blockProj e G i) := by
  intro σ _ x hx hx'
  have h : twist σ (fun i => blockProj e G i ⟨x,hx⟩) =
      fun i => blockProj e G i ⟨_,hx'⟩ := by
    apply blockGL_injective e
    rw [← twist_blockGL, blockGL_blockProj, blockGL_blockProj]
  exact congrFun h i

omit [TopologicalSpace R] in
lemma blockGL_mem_range [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (a : ∀ i, GL (n i) S) :
    blockGL e a ∈ (GeneralLinearGroup.map f).range ↔
      ∀ i, a i ∈ (GeneralLinearGroup.map f).range := by
  constructor
  · rintro ⟨b,hb⟩
    have he : b.val.map f = block e (fun i => (a i).val) :=
      congrArg Units.val hb
    let c := diagParts e e b.val
    have hc : (fun i => (c i).map f) = fun i => (a i).val :=
      calc
        _ = diagParts e e (b.val.map f) := rfl
        _ = _ := by rw [he]; exact diagParts_blocks ..
    have he' : b.val = block e c := by
      apply Matrix.map_injective hf
      dsimp only
      rw [he, map_blocks _ _ _ _ (map_zero f), hc]
    have hu : IsUnit (block e c) := he' ▸ b.isUnit
    intro i
    exact ⟨(((isUnit_block e _).mp hu) i).unit, Units.ext (congrFun hc i)⟩
  · intro h
    choose b hb using h
    exact ⟨blockGL e b, (map_blockGL e f b).trans (congrArg _ (funext hb))⟩

/-! ### Hodge maps and topology of domain products -/

lemma blockH_injective : Function.Injective (blockH e) := by
  intro x y hxy
  funext i s
  exact congrFun (blockGL_injective e (congrFun hxy s)) i

lemma continuous_blockH : Continuous (blockH e) := by
  apply continuous_pi
  intro s
  exact (continuous_blockGL e).comp (continuous_pi fun i =>
    (continuous_apply s).comp (continuous_apply i))

lemma continuous_of_blockH {X : Type} [TopologicalSpace X]
    {a : X → ∀ i, HMap (n i)} (h : Continuous (fun x => blockH e (a x))) :
    Continuous a := by
  apply continuous_pi; intro i
  apply continuous_pi; intro s
  exact (continuous_apply i).comp
    (continuous_of_blockGL e (continuous_pi_iff.mp h s))

variable (x : ∀ i, HMap (n i))

lemma conjH_block (a : ∀ i, GL (n i) ℂ) :
    conjH (blockGL e a) (blockH e x) =
      blockH e (fun i => conjH (a i) (x i)) := by
  funext s
  rw [conjH, blockH, ← map_inv, ← map_mul, ← map_mul]
  rfl

lemma hodgeMap_block (h : ∀ i, HodgeMap (G i) (x i)) :
    HodgeMap (blockGroup e G) (blockH e x) where
  mem s := (blockGL_mem _ _ _).mpr fun i => (h i).mem s
  map_one := by
    rw [blockH]
    have he : (fun i => x i 1) = 1 := funext fun i => (h i).map_one
    rw [he, map_one]
  map_mul s t := by
    simp only [blockH, ← map_mul]
    exact congrArg _ (funext fun i => (h i).map_mul s t)
  regular := (regular_blockGL e).comp (regular_pi fun i => (h i).regular)
  real s := by
    rw [blockH, blockH, twist_blockGL]
    exact congrArg _ (funext fun i => (h i).real s)

lemma mem_realOrbit_block {y : HMap N} :
    y ∈ realOrbit (blockGroup e G) (blockH e x) ↔
      ∃ z, (∀ i, z i ∈ realOrbit (G i) (x i)) ∧ blockH e z = y := by
  constructor
  · rintro ⟨b,hb,hr,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_blockGroup _ _ _).mp hb
    rw [isRationalPoint_blockGL] at hr
    exact ⟨_, fun i => ⟨_,ha i,hr i,rfl⟩, (conjH_block e x a).symm⟩
  · rintro ⟨z,hz,rfl⟩
    choose a ha hr he using hz
    exact ⟨_, (blockGL_mem _ _ _).mpr ha, (isRationalPoint_blockGL _).mpr hr,
      (conjH_block e x a).trans (congrArg _ (funext he))⟩

lemma blockH_mem_domain (z : ∀ i, HMap (n i))
    (hz : ∀ i, z i ∈ domain (G i) (x i)) :
    blockH e z ∈ domain (blockGroup e G) (blockH e x) := by
  let S := Set.univ.pi (fun i => domain (G i) (x i))
  have hc : IsPreconnected S := isPreconnected_univ_pi fun i =>
    isPreconnected_connectedComponentIn
  have him := hc.image _ (continuous_blockH e).continuousOn
  refine him.subset_connectedComponentIn ⟨x, fun i _ => mem_domain .., rfl⟩ ?_
    ⟨z, fun i _ => hz i, rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (mem_realOrbit_block e G x).mpr ⟨w, fun i => domain_subset (hw i trivial), rfl⟩

lemma exists_blockH_of_mem_domain {y : HMap N}
    (hy : y ∈ domain (blockGroup e G) (blockH e x)) :
    ∃ z, (∀ i, z i ∈ domain (G i) (x i)) ∧ blockH e z = y := by
  let S := domain (blockGroup e G) (blockH e x)
  have hc : IsPreconnected S := isPreconnected_connectedComponentIn
  choose f hr he using fun t : S =>
    (mem_realOrbit_block e G x).mp (domain_subset t.property)
  have hcf : Continuous f :=
    continuous_of_blockH e (continuous_subtype_val.congr (fun t => (he t).symm))
  refine ⟨_, fun i => ?_, he ⟨y,hy⟩⟩
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc
  refine (isPreconnected_range (continuous_pi_iff.mp hcf i)).subset_connectedComponentIn ?_ ?_
    (Set.mem_range_self _)
  · exact ⟨⟨blockH e x, mem_domain ..⟩, congrFun (blockH_injective e (he _)) i⟩
  · exact Set.range_subset_iff.mpr fun t => hr t i

def blockDomainEquiv :
    (∀ i, domain (G i) (x i)) ≃ domain (blockGroup e G) (blockH e x) :=
  Equiv.ofBijective
    (fun z => ⟨blockH e (fun i => (z i).val),
      blockH_mem_domain e G x _ fun i => (z i).property⟩)
    ⟨fun _ _ h => funext fun i =>
      Subtype.ext (congrFun (blockH_injective e (congrArg Subtype.val h)) i), by
      rintro ⟨y,hy⟩
      obtain ⟨z,hz,rfl⟩ := exists_blockH_of_mem_domain e G x hy
      exact ⟨fun i => ⟨_,hz i⟩, rfl⟩⟩

/-- Domain compatibility with products. -/
def blockDomain :
    (∀ i, domain (G i) (x i)) ≃ₜ domain (blockGroup e G) (blockH e x) where
  toEquiv := blockDomainEquiv e G x
  continuous_toFun := Continuous.subtype_mk
    ((continuous_blockH e).comp (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i))) _
  continuous_invFun := by
    have h : Continuous (fun t i => ((blockDomainEquiv e G x).symm t i).val) :=
      continuous_of_blockH e (continuous_subtype_val.congr fun t =>
        congrArg Subtype.val ((blockDomainEquiv e G x).apply_symm_apply t).symm)
    exact continuous_pi fun i => continuous_induced_rng.mpr (continuous_pi_iff.mp h i)

lemma val_blockDomain (z) :
    (blockDomain e G x z).val = blockH e (fun i => (z i).val) := rfl

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
