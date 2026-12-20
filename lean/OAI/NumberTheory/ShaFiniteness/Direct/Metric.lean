module

public import OAI.NumberTheory.ShaFiniteness.Direct.Mix
public import OAI.NumberTheory.ShaFiniteness.Direct.Restr
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# The subspace of block-split flags

The lattice map from the product of block intervals is an embedding.
The corresponding subspace is the product of the spaces of flags on
the block intervals. Hence metric formulas and flag calculus for mixing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
open Set (Iic)
open scoped unitInterval

universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
variable (b : Blocks L ι)

/-- Product lattice for split cuts. -/
abbrev Product := WProd (fun i => Iic (b.block i)) fun _ => ⟨1, one_pos⟩

/-- Include split cuts. -/
def assembleCut (A : b.Product) : L := ⨆ i, (A i : L)

lemma assembleCut_eq_glue (A : b.Product) : b.assembleCut A = b.glue fun i => A i :=
  iSup_congr fun i => (inf_eq_right.mpr (A i).property).symm

lemma split_assembleCut (A : b.Product) : b.Split (b.assembleCut A) := by
  rw [assembleCut_eq_glue]
  apply split_glue

lemma block_inf_assembleCut (i : ι) (A : b.Product) : b.block i ⊓ b.assembleCut A = A i := by
  rw [assembleCut_eq_glue, block_inf_glue]
  exact inf_eq_right.mpr (A i).property

lemma embed_assembleCut : Embed 1 b.assembleCut where
  nonneg := zero_le_one
  top := b.cover
  mono _ _ h := iSup_mono fun i => h i
  len_eq A := by
    rw [assembleCut, b.len_iSup fun i => (A i).property, WProd.len_eq]
    simp [len_Iic]
  inf A B := (b.iSup_inf (fun i => (A i).property) (fun i => (B i).property)).symm

variable [FlagTheory.{u}]

/-- Include product flags. -/
def incl (x : F b.Product) : F L := pushF b.assembleCut x

lemma cut_incl (x : F b.Product) (t : ℝ) :
    cut (b.incl x) t = b.assembleCut (cut x t) :=
  b.embed_assembleCut.toPush.cut_push x t

lemma fits_incl (x : F b.Product) : b.Fits (b.incl x) := by
  intro t
  rw [cut_incl]
  apply split_assembleCut

lemma isometry_incl : Isometry b.incl := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  exact (b.embed_assembleCut.dist_push_sq x y).trans (one_mul _)

@[simp] lemma restr_incl (i : ι) (x : F b.Product) :
    restr (b.block i) (b.incl x) = WProd.get x i := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_incl, block_inf_assembleCut, WProd.cut_get]

@[simp] lemma restr_mix (x : ι → F L) (i : ι) :
    restr (b.block i) (b.mix x) = restr (b.block i) (x i) := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_mix, block_inf_glue, coe_cut_restr]

@[simp] lemma restr_add (x : F L) (s : ι → ℝ) (i : ι) :
    restr (b.block i) (b.add x s) = shift (restr (b.block i) x) (s i) := by
  simp [add]

@[simp] lemma restr_flag (s : ι → ℝ) (i : ι) :
    restr (b.block i) (b.flag s) = anchor (s i) := by
  simp [flag]

lemma Fits.le_iff {b : Blocks L ι} {x y} (hx : b.Fits x) :
    x ≤ y ↔ ∀ i, restr (b.block i) x ≤ restr (b.block i) y := by
  refine ⟨fun h i => monotone_restr _ h, fun h => le_iff_cut.mpr fun t =>
    (hx t).le_iff.mpr fun i => ?_⟩
  rw [← coe_cut_restr, ← coe_cut_restr]
  exact cut_mono (h i) t

lemma Fits.ext_restr {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i, restr (b.block i) x = restr (b.block i) y) : x = y :=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma incl_join (x : ι → F L) :
    b.incl (WProd.join fun i => restr (b.block i) (x i)) = b.mix x :=
  (b.fits_incl _).ext_restr (b.fits_mix _) fun i => by simp

lemma Fits.exists_incl {b : Blocks L ι} {x} (hx : b.Fits x) :
    ∃ x', b.incl x' = x :=
  ⟨_, (b.incl_join _).trans hx.mix_const⟩

lemma continuous_mix : Continuous b.mix := by
  rw [← funext b.incl_join]
  refine b.isometry_incl.continuous.comp (WProd.continuous_join.comp ?_)
  exact continuous_pi fun i => (continuous_restr _).comp (continuous_apply i)

lemma isClosed_fits : IsClosed {x | b.Fits x} := by
  have : {x | b.Fits x} = Set.range b.incl :=
    Set.Subset.antisymm (fun _ h => Fits.exists_incl h) (by rintro _ ⟨_, rfl⟩; apply fits_incl)
  rw [this]
  exact b.isometry_incl.isClosedEmbedding.isClosed_range

section
variable {b} {x y : F L}

lemma Fits.len_eq (hx : b.Fits x) :
    len x = ∑ i, len (restr (b.block i) x) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.len_push x).trans (one_mul _)).trans ?_
  simpa using WProd.len_get x

lemma Fits.size_sq (hx : b.Fits x) :
    size x ^ 2 = ∑ i, size (restr (b.block i) x) ^ 2 := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.size_push_sq x).trans (one_mul _)).trans ?_
  simpa using WProd.size_sq_get x

lemma Fits.gap_eq (hx : b.Fits x) (hy : b.Fits y) :
    gap x y = ∑ i, gap (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.gap_push x y).trans (one_mul _)).trans ?_
  simpa using WProd.gap_get x y

lemma Fits.pair_eq (hx : b.Fits x) (hy : b.Fits y) :
    pair x y = ∑ i, pair (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.pair_push x y).trans (one_mul _)).trans ?_
  simpa using WProd.pair_get x y

lemma Fits.dist_sq (hx : b.Fits x) (hy : b.Fits y) :
    dist x y ^ 2 = ∑ i, dist (restr (b.block i) x) (restr (b.block i) y) ^ 2 := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.dist_push_sq x y).trans (one_mul _)).trans ?_
  simpa using WProd.dist_sq_get x y

lemma Fits.d1_eq (hx : b.Fits x) (hy : b.Fits y) :
    d1 x y = ∑ i, d1 (restr (b.block i) x) (restr (b.block i) y) := by
  simp_rw [OAI.NumberTheory.HeckeWeil.AR.d1_eq, hx.gap_eq hy, hy.gap_eq hx, Finset.sum_add_distrib]

lemma Fits.inf (hx : b.Fits x) (hy : b.Fits y) : b.Fits (x ⊓ y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊓ y) = b.incl x ⊓ b.incl y from
    b.embed_assembleCut.push_inf x y]
  apply fits_incl

lemma Fits.restr_inf (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (x ⊓ y) = restr (b.block i) x ⊓ restr (b.block i) y := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊓ y) = b.incl x ⊓ b.incl y from
    b.embed_assembleCut.push_inf x y]
  simp

lemma Fits.sup (hx : b.Fits x) (hy : b.Fits y) : b.Fits (x ⊔ y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊔ y) = b.incl x ⊔ b.incl y from
    b.embed_assembleCut.push_sup x y]
  apply fits_incl

lemma Fits.restr_sup (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (x ⊔ y) = restr (b.block i) x ⊔ restr (b.block i) y := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊔ y) = b.incl x ⊔ b.incl y from
    b.embed_assembleCut.push_sup x y]
  simp

lemma Fits.cadd (hx : b.Fits x) (hy : b.Fits y) : b.Fits (cadd x y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (cadd x y) = cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  apply fits_incl

lemma Fits.restr_cadd (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (OAI.NumberTheory.HeckeWeil.AR.cadd x y) = OAI.NumberTheory.HeckeWeil.AR.cadd (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (OAI.NumberTheory.HeckeWeil.AR.cadd x y) = OAI.NumberTheory.HeckeWeil.AR.cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  simp

lemma Fits.chord (hx : b.Fits x) (hy : b.Fits y) (t : I) : b.Fits (chord x y t) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (chord x y t) = chord (b.incl x) (b.incl y) t from
    b.embed_assembleCut.push_chord x y t]
  apply fits_incl

lemma Fits.restr_chord (hx : b.Fits x) (hy : b.Fits y) (t : I) (i : ι) :
    restr (b.block i) (OAI.NumberTheory.HeckeWeil.AR.chord x y t) = OAI.NumberTheory.HeckeWeil.AR.chord (restr (b.block i) x) (restr (b.block i) y) t := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (OAI.NumberTheory.HeckeWeil.AR.chord x y t) = OAI.NumberTheory.HeckeWeil.AR.chord (b.incl x) (b.incl y) t from
    b.embed_assembleCut.push_chord x y t]
  simp

lemma Fits.dil (hx : b.Fits x) (s : ℝ) : b.Fits (dil s x) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  rw [← show b.incl (dil s x) = dil s (b.incl x) from
    b.embed_assembleCut.toPush.push_dil s x]
  apply fits_incl

lemma Fits.clip (hx : b.Fits x) (s t : ℝ) : b.Fits (clip x s t) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  rw [← show b.incl (clip x s t) = clip (b.incl x) s t from
    b.embed_assembleCut.toPush.push_clip x s t]
  apply fits_incl

end

lemma Split.fits_indic {b : Blocks L ι} {A} (h : b.Split A) : b.Fits (indic A) := by
  intro t
  rw [indic, cut_ind]
  split_ifs <;> simp [h]

lemma mix_cadd {x y : ι → F L} (hx : ∀ i, b.Fits (x i)) (hy : ∀ i, b.Fits (y i)) :
    b.mix (fun i => cadd (x i) (y i)) = cadd (b.mix x) (b.mix y) := by
  refine (b.fits_mix _).ext_restr ((b.fits_mix _).cadd (b.fits_mix _)) fun i => ?_
  simp only [(b.fits_mix _).restr_cadd (b.fits_mix _), restr_mix, (hx i).restr_cadd (hy i)]

section
variable {x y : F L} {b}

lemma Fits.add_eq_cadd (hx : b.Fits x) (s : ι → ℝ) :
    b.add x s = OAI.NumberTheory.HeckeWeil.AR.cadd x (b.flag s) := by
  simpa [add, hx.mix_const, flag] using b.mix_cadd (fun _ => hx) (fun i => b.fits_anchor (s i))

lemma Fits.cadd_add_right (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    OAI.NumberTheory.HeckeWeil.AR.cadd x (b.add y s) = b.add (OAI.NumberTheory.HeckeWeil.AR.cadd x y) s := by
  refine (hx.cadd (b.fits_add _ _)).ext_restr (b.fits_add _ _) fun i => ?_
  rw [hx.restr_cadd (b.fits_add _ _), restr_add, restr_add, hx.restr_cadd hy, cadd_shift_right]

lemma Fits.dist_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    dist (b.add x s) (b.add y s) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [(b.fits_add _ _).dist_sq (b.fits_add _ _), hx.dist_sq hy]
  simp

lemma Fits.gap_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    gap (b.add x s) (b.add y s) = gap x y := by
  rw [(b.fits_add _ _).gap_eq (b.fits_add _ _), hx.gap_eq hy]
  simp

lemma Fits.d1_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    d1 (b.add x s) (b.add y s) = d1 x y := by
  rw [(b.fits_add _ _).d1_eq (b.fits_add _ _), hx.d1_eq hy]
  simp

lemma Fits.pair_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    pair (b.add x s) y = pair x y + pair (b.flag s) y := by
  rw [(b.fits_add _ _).pair_eq hy, hx.pair_eq hy, (b.fits_flag _).pair_eq hy]
  simp [pair_shift_left, Finset.sum_add_distrib]

end

lemma zero_add_eq_flag (s : ι → ℝ) : b.add 0 s = b.flag s := by
  rw [b.fits_zero.add_eq_cadd]
  simp

lemma add_anchor (t : ℝ) (s : ι → ℝ) : b.add (anchor t) s = shift (b.flag s) t := by
  rw [(b.fits_anchor _).add_eq_cadd, anchor_cadd]

lemma mono_add (s : ι → ℝ) : Monotone (fun x => b.add x s) :=
  fun _ _ h => b.mono_mix fun _ => shift_mono _ h

lemma mono_flag : Monotone b.flag :=
  fun _ _ h => b.mono_mix fun i => anchor_mono (h i)

lemma add_shift (x : F L) (t : ℝ) (s : ι → ℝ) :
    b.add (shift x t) s = shift (b.add x s) t := by
  simp [add, shift_shift, shift_mix, add_comm]

lemma size_flag_sq (s : ι → ℝ) :
    size (b.flag s) ^ 2 = ∑ i, len (b.block i) * s i ^ 2 := by
  rw [(b.fits_flag _).size_sq]
  simp [size_sq_anchor, rate_F, total_Iic]

end OAI.NumberTheory.ShaFiniteness.Blocks
