module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Strict

/-!
# Tensor operations for opposed filtrations

For a bilinear map respecting three filtrations, Deligne pieces map to Deligne pieces of
the sum bidegree. Also, tensoring two triples of opposed filtrations (by the usual tensor
filtrations) gives opposed filtrations, and the Deligne splitting tensors.
We also treat single-step filtrations, shifts and duals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open DirectSum

/-! ## Convolution -/

section

variable {R : Type*} [CommRing R] {M N P : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {ι : Type*}

/-- Tensor filtration or grading.
We take the sum of images by a specified bilinear map, over indices
summing to the given one. -/
def convSub [Add ι] (f : M →ₗ[R] N →ₗ[R] P)
    (A : ι → Submodule R M) (B : ι → Submodule R N) (k : ι) : Submodule R P :=
  ⨆ i, ⨆ j, ⨆ _ : i + j = k, Submodule.map₂ f (A i) (B j)

variable {f : M →ₗ[R] N →ₗ[R] P} {A : ι → Submodule R M} {B : ι → Submodule R N}

section
variable [Add ι]

lemma le_convSub (f : M →ₗ[R] N →ₗ[R] P) (A : ι → Submodule R M)
    (B : ι → Submodule R N) {i j k} (he : i + j = k) :
    Submodule.map₂ f (A i) (B j) ≤ convSub f A B k :=
  le_iSup₂_of_le i j (le_iSup_of_le he le_rfl)

lemma convSub_le {S : Submodule R P} {k}
    (h : ∀ i j, i + j = k → Submodule.map₂ f (A i) (B j) ≤ S) :
    convSub f A B k ≤ S :=
  iSup₂_le fun i j => iSup_le (h i j)

lemma apply_mem_convSub (f : M →ₗ[R] N →ₗ[R] P)
    {i j x y} (hx : x ∈ A i) (hy : y ∈ B j) :
    f x y ∈ convSub f A B (i+j) :=
  le_convSub f A B rfl (Submodule.apply_mem_map₂ f hx hy)

omit [Add ι] in
lemma le_part_of_le {p : ι → Prop} (i) (hi : p i) {S} (h : S ≤ A i) : S ≤ part A p :=
  h.trans (le_part _ _ hi)

lemma convSub_eq_part (f : M →ₗ[R] N →ₗ[R] P)
    (A : ι → Submodule R M) (B : ι → Submodule R N) :
    convSub f A B = fun k =>
      part (fun t : ι × ι => Submodule.map₂ f (A t.1) (B t.2)) (fun t => t.1 + t.2 = k) := by
  funext k
  exact le_antisymm (convSub_le fun i j he => le_part_of_le (i,j) he le_rfl)
    (part_le fun _ he => le_convSub _ _ _ he)

lemma finite_convSub (f : M →ₗ[R] N →ₗ[R] P)
    (ha : Set.Finite {i | A i ≠ ⊥}) (hb : Set.Finite {i | B i ≠ ⊥}) :
    Set.Finite {k | convSub f A B k ≠ ⊥} := by
  apply (ha.image2 (· + ·) hb).subset
  intro k hk
  by_contra h
  apply hk
  refine bot_unique (convSub_le fun i j he => ?_)
  by_cases hi : A i = ⊥
  · rw [hi, Submodule.map₂_bot_left]
  by_cases hj : B j = ⊥
  · rw [hj, Submodule.map₂_bot_right]
  exact (h ⟨i,hi,j,hj,he⟩).elim

lemma iSup_convSub (f : M →ₗ[R] N →ₗ[R] P)
    (A : ι → Submodule R M) (B : ι → Submodule R N) :
    ⨆ k, convSub f A B k = Submodule.map₂ f (iSup A) (iSup B) := by
  refine le_antisymm (iSup_le fun _ => convSub_le fun i j _ =>
    Submodule.map₂_le_map₂ (le_iSup A i) (le_iSup B j)) ?_
  simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
  exact iSup₂_le fun i j => le_iSup_of_le _ (le_convSub _ _ _ rfl)

end

section
variable [AddCommGroup ι]

lemma convSub_def (f : M →ₗ[R] N →ₗ[R] P)
    (A : ι → Submodule R M) (B : ι → Submodule R N) (k) :
    convSub f A B k = ⨆ i, Submodule.map₂ f (A i) (B (k-i)) := by
  refine le_antisymm (convSub_le fun i j he => ?_)
    (iSup_le fun i => le_convSub _ _ _ (add_sub_cancel ..))
  subst k
  exact le_iSup_of_le i (by rw [add_sub_cancel_left])

variable [PartialOrder ι] [IsOrderedAddMonoid ι]

lemma monotone_convSub (f : M →ₗ[R] N →ₗ[R] P) (A : ι → Submodule R M)
    (hb : Monotone B) : Monotone (convSub f A B) := by
  intro k l h
  rw [convSub_def, convSub_def]
  exact iSup_mono fun i => Submodule.map₂_le_map₂_right (hb (sub_le_sub_right h i))

lemma antitone_convSub (f : M →ₗ[R] N →ₗ[R] P) (A : ι → Submodule R M)
    (hb : Antitone B) : Antitone (convSub f A B) := by
  intro k l h
  rw [convSub_def, convSub_def]
  exact iSup_mono fun i => Submodule.map₂_le_map₂_right (hb (sub_le_sub_right h i))

end

section

variable {M' N' P' : Type*}
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P']
variable {f' : M' →ₗ[R] N' →ₗ[R] P'}
variable {σ : R →+* R} [RingHomSurjective σ]
variable {a : M →ₛₗ[σ] M'} {b : N →ₛₗ[σ] N'} {c : P →ₛₗ[σ] P'}

lemma map_map₂_eq (h : ∀ x y, c (f x y) = f' (a x) (b y))
    (S : Submodule R M) (T : Submodule R N) :
    (Submodule.map₂ f S T).map c = Submodule.map₂ f' (S.map a) (T.map b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
    intro x hx y hy
    rw [Submodule.mem_comap, h]
    exact Submodule.apply_mem_map₂ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
  · rw [Submodule.map₂_le]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_, Submodule.apply_mem_map₂ _ hx hy, h x y⟩

lemma map_convSub [Add ι] (h : ∀ x y, c (f x y) = f' (a x) (b y))
    (A : ι → Submodule R M) (B : ι → Submodule R N) (k : ι) :
    (convSub f A B k).map c =
      convSub f' (fun i => (A i).map a) (fun j => (B j).map b) k := by
  simp only [convSub, Submodule.map_iSup, map_map₂_eq h]

end

/-! ### Convolution of filtrations split by gradings -/

private lemma map₂_part_le {S : Submodule R P} {p q : ι → Prop}
    (h : ∀ i, p i → ∀ j, q j → Submodule.map₂ f (A i) (B j) ≤ S) :
    Submodule.map₂ f (part A p) (part B q) ≤ S := by
  simp only [part, Submodule.map₂_iSup_left]
  simp only [Submodule.map₂_iSup_right]
  exact iSup₂_le fun i hi => iSup₂_le (h i hi)

section
variable [Add ι]
variable {κ : Type*} [AddCommGroup κ] [PartialOrder κ] [IsOrderedAddMonoid κ]

lemma convSub_part_le (f : M →ₗ[R] N →ₗ[R] P)
    (A : ι → Submodule R M) (B : ι → Submodule R N)
    (d : ι → κ) (hd : ∀ i j, d (i+j) = d i + d j) (k) :
    convSub f (fun a => part A (fun i => d i ≤ a)) (fun b => part B (fun j => d j ≤ b)) k =
      part (convSub f A B) (fun i => d i ≤ k) := by
  apply le_antisymm
  · refine convSub_le fun a b he => map₂_part_le fun i hi j hj => ?_
    exact le_part_of_le (i+j) (by rw [hd, ← he]; exact add_le_add hi hj)
      (le_convSub _ _ _ rfl)
  · refine part_le fun i hi => convSub_le fun a b he => ?_
    subst i
    rw [hd] at hi
    refine le_trans ?_ (le_convSub _ _ _ (add_sub_cancel (d a) k))
    exact Submodule.map₂_le_map₂ (le_part _ a le_rfl)
      (le_part _ b (le_sub_iff_add_le'.mpr hi))

lemma convSub_part_ge (f : M →ₗ[R] N →ₗ[R] P)
    (A : ι → Submodule R M) (B : ι → Submodule R N)
    (d : ι → κ) (hd : ∀ i j, d (i+j) = d i + d j) (k) :
    convSub f (fun a => part A (fun i => a ≤ d i)) (fun b => part B (fun j => b ≤ d j)) k =
      part (convSub f A B) (fun i => k ≤ d i) :=
  convSub_part_le (κ := κᵒᵈ) f A B d hd k

end

/-! ### Direct sums tensor -/

lemma map₂_top_of_isTensorProduct (hf : IsTensorProduct f) :
    Submodule.map₂ f ⊤ ⊤ = ⊤ :=
  top_unique fun x _ => hf.inductionOn x
    (fun _ _ => Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top)
    (fun _ _ => add_mem)

lemma internal_tensor
    [DecidableEq ι] {κ : Type*} [DecidableEq κ] {B : κ → Submodule R N}
    (ha : IsInternal A) (hb : IsInternal B) (hf : IsTensorProduct f) :
    IsInternal (fun t : ι × κ => Submodule.map₂ f (A t.1) (B t.2)) := by
  apply isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply iSupIndep_of_proj (fun t => hf.map hf (ha.proj t.1) (hb.proj t.2))
    · rintro ⟨i,j⟩
      change Submodule.map₂ f (A i) (B j) ≤
        (hf.map hf (ha.proj i) (hb.proj j)).eqLocus .id
      rw [Submodule.map₂_le]
      intro x hx y hy
      rw [LinearMap.mem_eqLocus, hf.map_eq, ha.proj_same hx, hb.proj_same hy]
      rfl
    · rintro ⟨i,j⟩ ⟨k,l⟩ hne
      change Submodule.map₂ f (A k) (B l) ≤
        LinearMap.ker (hf.map hf (ha.proj i) (hb.proj j))
      rw [Submodule.map₂_le]
      intro x hx y hy
      rw [LinearMap.mem_ker, hf.map_eq]
      rw [Ne, Prod.mk.injEq, not_and_or] at hne
      rcases hne with hi|hj
      · rw [ha.proj_ne hi hx, map_zero]; rfl
      · rw [hb.proj_ne hj hy, map_zero]
  · rw [← map₂_top_of_isTensorProduct hf,
      ← ha.submodule_iSup_eq_top, ← hb.submodule_iSup_eq_top, Submodule.map₂_iSup_left]
    simp only [Submodule.map₂_iSup_right, iSup_prod]

lemma internal_convSub [Add ι] [DecidableEq ι]
    (ha : IsInternal A) (hb : IsInternal B) (hf : IsTensorProduct f) :
    IsInternal (convSub f A B) := by
  rw [convSub_eq_part]
  exact (internal_tensor ha hb hf).coarsen _

end

/-! ## Bilinear compatibility -/

variable {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']
variable {W F G : ℤ → Submodule ℂ V} {W' F' G' : ℤ → Submodule ℂ V'}
variable {W'' F'' G'' : ℤ → Submodule ℂ V''}
variable {f : V →ₗ[ℂ] V' →ₗ[ℂ] V''}

/-- Bilinear map respecting three filtrations. -/
structure TripleBilinear
    (W F G : ℤ → Submodule ℂ V)
    (W' F' G' : ℤ → Submodule ℂ V')
    (W'' F'' G'' : ℤ → Submodule ℂ V'')
    (f : V →ₗ[ℂ] V' →ₗ[ℂ] V'') : Prop where
  mapW (n n') : Submodule.map₂ f (W n) (W' n') ≤ W'' (n+n')
  mapF (p p') : Submodule.map₂ f (F p) (F' p') ≤ F'' (p+p')
  mapG (q q') : Submodule.map₂ f (G q) (G' q') ≤ G'' (q+q')

namespace TripleBilinear

lemma tensor
    (W F G : ℤ → Submodule ℂ V)
    (W' F' G' : ℤ → Submodule ℂ V')
    (f : V →ₗ[ℂ] V' →ₗ[ℂ] V'') :
    TripleBilinear W F G W' F' G' (convSub f W W') (convSub f F F') (convSub f G G') f where
  mapW _ _ := le_convSub _ _ _ rfl
  mapF _ _ := le_convSub _ _ _ rfl
  mapG _ _ := le_convSub _ _ _ rfl

variable (hf : TripleBilinear W F G W' F' G' W'' F'' G'' f)
include hf

lemma swap : TripleBilinear W G F W' G' F' W'' G'' F'' f :=
  ⟨hf.mapW, hf.mapG, hf.mapF⟩

lemma mapWF (n p n' p') :
    Submodule.map₂ f (W n ⊓ F p) (W' n' ⊓ F' p') ≤ W'' (n+n') ⊓ F'' (p+p') :=
  le_inf
    (le_trans (Submodule.map₂_le_map₂ inf_le_left inf_le_left) (hf.mapW _ _))
    (le_trans (Submodule.map₂_le_map₂ inf_le_right inf_le_right) (hf.mapF _ _))

/-- Bilinear compatibility doesn't even need opposition. -/
theorem map_piece (hG : Antitone G'') (i j) :
    Submodule.map₂ f (delignePiece W F G i) (delignePiece W' F' G' j) ≤
      delignePiece W'' F'' G'' (i+j) := by
  rcases i with ⟨p,q⟩
  rcases j with ⟨p',q'⟩
  change _ ≤ delignePiece _ _ _ (p+p',q+q')
  have hw : (p+p')+(q+q') = (p+q)+(p'+q') := by omega
  rw [delignePiece_def _ _ _ rfl, delignePiece_def _ _ _ rfl,
    delignePiece_def _ _ _ hw]
  refine le_inf (le_trans (Submodule.map₂_le_map₂ inf_le_left inf_le_left)
    (hf.mapWF ..)) ?_
  refine le_trans (Submodule.map₂_le_map₂ inf_le_right inf_le_right) ?_
  rw [Submodule.map₂_sup_left, Submodule.map₂_sup_right, Submodule.map₂_sup_right]
  have bound (n a n' a') (hn : n + n' ≤ (p+q)+(p'+q'))
      (ha : n+n' - (p+p') + 1 ≤ a+a') :
      Submodule.map₂ f (W n ⊓ G a) (W' n' ⊓ G' a') ≤
        deligneTail W'' G'' ((p+q)+(p'+q')) (p+p') :=
    (hf.swap.mapWF ..).trans (le_iSup₂_of_le _ hn (inf_le_inf_left _ (hG ha)))
  simp only [deligneTail, Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
  refine sup_le (sup_le (le_sup_of_le_left (hf.swap.mapWF ..)) ?_) (sup_le ?_ ?_)
  · exact le_sup_of_le_right (iSup₂_le fun _ _ => bound _ _ _ _ (by omega) (by omega))
  · exact le_sup_of_le_right (iSup₂_le fun _ _ => bound _ _ _ _ (by omega) (by omega))
  · exact le_sup_of_le_right (iSup₂_le fun _ _ => iSup₂_le fun _ _ =>
      bound _ _ _ _ (by omega) (by omega))

theorem map_column (hG : Antitone G'') (p p') :
    Submodule.map₂ f (deligneColumn W F G p) (deligneColumn W' F' G' p') ≤
      deligneColumn W'' F'' G'' (p+p') := by
  simp only [deligneColumn, Submodule.map₂_iSup_left]
  simp only [Submodule.map₂_iSup_right]
  exact iSup₂_le fun q q' => le_iSup_of_le (q+q') (hf.map_piece hG _ _)

end TripleBilinear

/-! ## Tensor products -/

variable {I J : ℤ × ℤ → Submodule ℂ V}
variable {I' J' : ℤ × ℤ → Submodule ℂ V'}

lemma BiSplits.tensor (h : BiSplits W F I) (h' : BiSplits W' F' I')
    (hf : IsTensorProduct f) :
    BiSplits (convSub f W W') (convSub f F F') (convSub f I I') where
  internal := internal_convSub h.internal h'.internal hf
  finite := finite_convSub _ h.finite h'.finite
  eqW n := by
    simp only [funext h.eqW, funext h'.eqW]
    exact convSub_part_le f I I' (fun i => i.1 + i.2)
      (fun i j => by dsimp; omega) n
  eqF p := by
    simp only [funext h.eqF, funext h'.eqF]
    exact convSub_part_ge f I I' Prod.fst (fun _ _ => rfl) p

private lemma tensor_aux_le
    {S T : Submodule ℂ V} {S' T' : Submodule ℂ V'}
    {n n' : ℤ}
    (hs' : S' ≤ W' n') (ht : T ≤ W n)
    (hst : S ≤ T ⊔ W (n-1)) (hst' : S' ≤ T' ⊔ W' (n'-1)) :
    Submodule.map₂ f S S' ≤ Submodule.map₂ f T T' ⊔ convSub f W W' (n+n'-1) := by
  refine le_trans (Submodule.map₂_le_map₂_left hst) ?_
  rw [Submodule.map₂_sup_left]
  apply sup_le
  · refine le_trans (Submodule.map₂_le_map₂_right hst') ?_
    rw [Submodule.map₂_sup_right]
    exact sup_le le_sup_left (le_sup_of_le_right
      (le_trans (Submodule.map₂_le_map₂_left ht) (le_convSub _ _ _ (by omega))))
  · exact le_sup_of_le_right
      (le_trans (Submodule.map₂_le_map₂_right hs') (le_convSub _ _ _ (by omega)))

private lemma BiAligned.tensor_le
    (ha : BiAligned W I J) (ha' : BiAligned W' I' J')
    (hJ : BiSplits W G J) (hI' : BiSplits W' F' I')
    (n p q : ℤ) (he : p + q = n) :
    convSub f I I' (p,q) ≤ convSub f J J' (q,p) ⊔ convSub f W W' (n-1) := by
  apply convSub_le
  rintro ⟨a,b⟩ ⟨a',b'⟩ hab
  change (_,_) = (_,_) at hab
  injection hab with hp hq
  have : n = (b+a)+(a'+b') := by omega
  rw [this]
  refine le_trans (tensor_aux_le (hI'.le_W _) (hJ.le_W (b,a))
    (ha.le (add_comm ..)) (ha'.le rfl)) ?_
  exact sup_le_sup (le_convSub _ _ _ (Prod.ext hq hp)) le_rfl

lemma BiAligned.tensor (f : V →ₗ[ℂ] V' →ₗ[ℂ] V'')
    (ha : BiAligned W I J) (ha' : BiAligned W' I' J')
    (hI : BiSplits W F I) (hJ : BiSplits W G J)
    (hI' : BiSplits W' F' I') (hJ' : BiSplits W' G' J') :
    BiAligned (convSub f W W') (convSub f I I') (convSub f J J') :=
  .of_le (ha.tensor_le ha' hJ hI') (ha.symm.tensor_le ha'.symm hI hJ')

namespace IsOpposed

variable (h : IsOpposed W F G) (h' : IsOpposed W' F' G')
include h h'

theorem tensor (hf : IsTensorProduct f) :
    IsOpposed (convSub f W W') (convSub f F F') (convSub f G G') :=
  (h.biSplits.tensor h'.biSplits hf).opposed
    (h.swap.biSplits.tensor h'.swap.biSplits hf)
    (h.biAligned.tensor f h'.biAligned h.biSplits h.swap.biSplits
      h'.biSplits h'.swap.biSplits)

theorem tensor_piece (hf : IsTensorProduct f) :
    delignePiece (convSub f W W') (convSub f F F') (convSub f G G') =
      convSub f (delignePiece W F G) (delignePiece W' F' G') := by
  symm
  have ht := h.tensor h' hf
  apply (internal_convSub h.internal h'.internal hf).eq_of_le ht.internal
  intro k
  apply convSub_le
  rintro i j rfl
  exact (TripleBilinear.tensor W F G W' F' G' f).map_piece ht.antiG i j

theorem tensor_column (hf : IsTensorProduct f) :
    deligneColumn (convSub f W W') (convSub f F F') (convSub f G G') =
      convSub f (deligneColumn W F G) (deligneColumn W' F' G') := by
  symm
  have ht := h.tensor h' hf
  apply (internal_convSub h.internal_column h'.internal_column hf).eq_of_le ht.internal_column
  intro k
  apply convSub_le
  rintro i j rfl
  exact (TripleBilinear.tensor W F G W' F' G' f).map_column ht.antiG i j

end IsOpposed

open TensorProduct

lemma lift_map_convSub (f : V →ₗ[ℂ] V' →ₗ[ℂ] V'')
    {ι : Type*} [Add ι] (A : ι → Submodule ℂ V) (B : ι → Submodule ℂ V') (k : ι) :
    (convSub (mk ℂ V V') A B k).map (TensorProduct.lift f) =
      convSub f A B k := by
  rw [map_convSub (a := LinearMap.id) (b := LinearMap.id) (f' := f) (by simp)]
  simp only [Submodule.map_id]

namespace TripleBilinear

variable (hf : TripleBilinear W F G W' F' G' W'' F'' G'' f)
include hf

lemma lift :
    TripleMap (convSub (TensorProduct.mk ℂ V V') W W') (convSub (TensorProduct.mk ℂ V V') F F')
      (convSub (TensorProduct.mk ℂ V V') G G') W'' F'' G'' (TensorProduct.lift f) where
  mapW n := by
    rw [lift_map_convSub]; apply convSub_le; rintro _ _ rfl; exact hf.mapW ..
  mapF p := by
    rw [lift_map_convSub]; apply convSub_le; rintro _ _ rfl; exact hf.mapF ..
  mapG q := by
    rw [lift_map_convSub]; apply convSub_le; rintro _ _ rfl; exact hf.mapG ..

variable (h : IsOpposed W F G) (h' : IsOpposed W' F' G') (h'' : IsOpposed W'' F'' G'')
include h h' h''

lemma strictW (n) :
    convSub f W W' n = LinearMap.range (TensorProduct.lift f) ⊓ W'' n := by
  rw [← lift_map_convSub]
  exact hf.lift.strictW (h.tensor h' (TensorProduct.isTensorProduct ..)) h'' _

lemma strictF (p) :
    convSub f F F' p = LinearMap.range (TensorProduct.lift f) ⊓ F'' p := by
  rw [← lift_map_convSub]
  exact hf.lift.strictF (h.tensor h' (TensorProduct.isTensorProduct ..)) h'' _

lemma strictG (q) :
    convSub f G G' q = LinearMap.range (TensorProduct.lift f) ⊓ G'' q :=
  hf.swap.strictF h.swap h'.swap h''.swap _

lemma strict_piece (i) :
    convSub f (delignePiece W F G) (delignePiece W' F' G') i =
      LinearMap.range (TensorProduct.lift f) ⊓ delignePiece W'' F'' G'' i := by
  rw [← lift_map_convSub, ← h.tensor_piece h' (TensorProduct.isTensorProduct ..)]
  exact hf.lift.strict_piece (h.tensor h' (TensorProduct.isTensorProduct ..)) h'' _

lemma strict_column (p) :
    convSub f (deligneColumn W F G) (deligneColumn W' F' G') p =
      LinearMap.range (TensorProduct.lift f) ⊓ deligneColumn W'' F'' G'' p := by
  rw [← lift_map_convSub, ← h.tensor_column h' (TensorProduct.isTensorProduct ..)]
  exact hf.lift.strict_column (h.tensor h' (TensorProduct.isTensorProduct ..)) h'' _

end TripleBilinear

/-! ## Single-type structures -/

variable (V)

/-- Increasing filtration with a single step. -/
def stepW (w n : ℤ) : Submodule ℂ V := if w ≤ n then ⊤ else ⊥

/-- Decreasing filtration with a single step. -/
def stepF (a p : ℤ) : Submodule ℂ V := if p ≤ a then ⊤ else ⊥

lemma stepW_mono (w) : Monotone (stepW V w) := by
  intro _ _ h
  unfold stepW
  split_ifs <;> first | exact bot_le | exact le_top | omega

lemma stepF_anti (a) : Antitone (stepF V a) := by
  intro _ _ h
  unfold stepF
  split_ifs <;> first | exact bot_le | exact le_top | omega

lemma isOpposed_step (a b) : IsOpposed (stepW V (a+b)) (stepF V a) (stepF V b) where
  monoW := stepW_mono ..
  antiF := stepF_anti ..
  antiG := stepF_anti ..
  botW := ⟨a+b-1, ite_eq_right (by omega)⟩
  topW := ⟨a+b, ite_eq_left le_rfl⟩
  botF := ⟨a+1, ite_eq_right (by omega)⟩
  topF := ⟨a, ite_eq_left le_rfl⟩
  botG := ⟨b+1, ite_eq_right (by omega)⟩
  topG := ⟨b, ite_eq_left le_rfl⟩
  disjoint n p q he := by
    by_cases hw : a+b ≤ n
    · rcases show ¬p ≤ a ∨ ¬q ≤ b from by omega with hp|hq
      · rw [stepF, ite_eq_right hp, inf_bot_eq, sup_bot_eq]
        exact inf_le_left
      · rw [stepF.eq_def V b, ite_eq_right hq, inf_bot_eq, sup_bot_eq]
        exact inf_le_right
    · rw [stepW.eq_def V _ n, ite_eq_right hw, bot_inf_eq, sup_bot_eq]
      exact inf_le_left
  spanning n p q he := by
    by_cases hw : a+b ≤ n-1
    · rw [stepW.eq_def V _ (n-1), ite_eq_left hw, top_sup_eq, top_sup_eq]
      exact le_top
    rcases show p ≤ a ∨ q ≤ b from by omega with hp|hq
    · rw [stepF, ite_eq_left hp, inf_top_eq]
      exact le_sup_of_le_left le_sup_right
    · rw [stepF.eq_def V b, ite_eq_left hq, inf_top_eq]
      exact le_sup_right

lemma delignePiece_step_top (a b) :
    delignePiece (stepW V (a+b)) (stepF V a) (stepF V b) (a,b) = ⊤ := by
  apply top_unique
  refine le_trans ?_ (inf_le_delignePiece ..)
  simp [stepW, stepF]

lemma delignePiece_step (a b i) :
    delignePiece (stepW V (a+b)) (stepF V a) (stepF V b) i =
      if i = (a,b) then ⊤ else ⊥ := by
  split_ifs with he
  · rw [he, delignePiece_step_top]
  · have h := (isOpposed_step V a b).independent_piece.pairwiseDisjoint he
    rw [Function.onFun, delignePiece_step_top] at h
    exact bot_unique (h le_rfl le_top)

variable {V}

/-! ## Shifts -/

private lemma ex_shift {S : Type*} {H : ℤ → S} {x : S} (h : ∃ p, H p = x) (a : ℤ) :
    ∃ p, H (p-a) = x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p+a, by rwa [add_sub_cancel_right]⟩

lemma IsOpposed.shift (h : IsOpposed W F G) (a b : ℤ) :
    IsOpposed (fun n => W (n-(a+b))) (fun p => F (p-a)) (fun q => G (q-b)) where
  monoW := fun _ _ hn => h.monoW (sub_le_sub_right hn _)
  antiF := fun _ _ hp => h.antiF (sub_le_sub_right hp _)
  antiG := fun _ _ hq => h.antiG (sub_le_sub_right hq _)
  botW := ex_shift h.botW _
  topW := ex_shift h.topW _
  botF := ex_shift h.botF _
  topF := ex_shift h.topF _
  botG := ex_shift h.botG _
  topG := ex_shift h.topG _
  disjoint n p q hpq := by
    rw [sub_right_comm n 1]
    exact h.disjoint _ _ _ (by omega)
  spanning n p q hpq := by
    rw [sub_right_comm n 1]
    exact h.spanning _ _ _ (by omega)

lemma deligneTail_shift (W G : ℤ → Submodule ℂ V) (a b n p : ℤ) :
    deligneTail (fun j => W (j-(a+b))) (fun q => G (q-b)) n p =
      deligneTail W G (n-(a+b)) (p-a) := by
  apply le_antisymm
  · refine iSup₂_le fun j hj => le_iSup₂_of_le (j-(a+b)) (by omega) ?_
    dsimp
    rw [show j-p+1-b = j-(a+b)-(p-a)+1 by omega]
  · refine iSup₂_le fun j hj => le_iSup₂_of_le (j+(a+b)) (by omega) ?_
    dsimp
    rw [add_sub_cancel_right, show j+(a+b)-p+1-b = j-(p-a)+1 by omega]

lemma delignePiece_shift (W F G : ℤ → Submodule ℂ V) (a b : ℤ) (i) :
    delignePiece (fun n => W (n-(a+b))) (fun p => F (p-a)) (fun q => G (q-b)) i =
      delignePiece W F G (i-(a,b)) := by
  simp only [delignePiece, deligneTail_shift, Prod.fst_sub, Prod.snd_sub]
  rw [show i.1+i.2-(a+b) = i.1-a+(i.2-b) by omega]

/-! ## Duals -/

/-- Dual filtration, adjusted by an integer. `k = -1` for an increasing filtration
and `k = 1` for a decreasing filtration. -/
def dualSteps (k : ℤ) (W : ℤ → Submodule ℂ V) (i : ℤ) : Submodule ℂ (Module.Dual ℂ V) :=
  (W (k-i)).dualAnnihilator

private lemma dual_bot (h : ∃ n, W n = ⊤) (k : ℤ) : ∃ n, dualSteps k W n = ⊥ := by
  obtain ⟨n,hn⟩ := h
  exact ⟨k-n, by rw [dualSteps, sub_sub_cancel, hn, Submodule.dualAnnihilator_top]⟩

private lemma dual_top (h : ∃ n, W n = ⊥) (k : ℤ) : ∃ n, dualSteps k W n = ⊤ := by
  obtain ⟨n,hn⟩ := h
  exact ⟨k-n, by rw [dualSteps, sub_sub_cancel, hn, Submodule.dualAnnihilator_bot]⟩

private lemma dual_slice (h : Monotone W) (n p : ℤ) :
    dualSteps (-1) W (n-1) ⊔ (dualSteps (-1) W n ⊓ dualSteps 1 F p) =
      (W (-n-1) ⊔ (W (-n) ⊓ F (1-p))).dualAnnihilator := by
  unfold dualSteps
  rw [show -1-(n-1) = -n by omega, show -1-n = -n-1 by omega,
    ← Submodule.dualAnnihilator_sup_eq, ← Subspace.dualAnnihilator_inf_eq]
  rw [inf_comm, sup_inf_assoc_of_le _ (h (by omega)), inf_comm]

private lemma slice_pair {α : Type*} [SemilatticeSup α] (x y z : α) :
    x ⊔ y ⊔ z = (x ⊔ y) ⊔ (x ⊔ z) := by
  rw [← sup_assoc (x ⊔ y), sup_eq_left.mpr le_sup_left]

theorem IsOpposed.dual (h : IsOpposed W F G) :
    IsOpposed (dualSteps (-1) W) (dualSteps 1 F) (dualSteps 1 G) where
  monoW := fun _ _ hn => Submodule.dualAnnihilator_anti (h.monoW (sub_le_sub_left hn _))
  antiF := fun _ _ hp => Submodule.dualAnnihilator_anti (h.antiF (sub_le_sub_left hp _))
  antiG := fun _ _ hq => Submodule.dualAnnihilator_anti (h.antiG (sub_le_sub_left hq _))
  botW := dual_bot h.topW _
  topW := dual_top h.botW _
  botF := dual_bot h.topF _
  topF := dual_top h.botF _
  botG := dual_bot h.topG _
  topG := dual_top h.botG _
  disjoint n p q he := by
    rw [dual_slice h.monoW, dual_slice h.monoW, ← Submodule.dualAnnihilator_sup_eq,
      ← slice_pair, dualSteps, show -1-(n-1) = -n by omega]
    exact Submodule.dualAnnihilator_anti (h.spanning _ _ _ (by omega))
  spanning n p q he := by
    rw [slice_pair, dual_slice h.monoW, dual_slice h.monoW, ← Subspace.dualAnnihilator_inf_eq,
      dualSteps, show -1-n = -n-1 by omega]
    exact Submodule.dualAnnihilator_anti (h.disjoint _ _ _ (by omega))

private lemma dual_ev (h : Antitone F) (p q) :
    Submodule.map₂ (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] _) (dualSteps 1 F p) (F q)
      ≤ stepF ℂ 0 (p+q) := by
  by_cases hp : p + q ≤ 0
  · rw [stepF, ite_eq_left hp]; exact le_top
  rw [stepF, ite_eq_right hp, Submodule.map₂_le]
  intro x hx y hy
  exact (Submodule.mem_bot _).mpr
    ((Submodule.mem_dualAnnihilator _).mp hx y (h (by omega) hy))

namespace IsOpposed

variable (h : IsOpposed W F G)
include h

lemma tripleBilinear_eval :
    TripleBilinear (dualSteps (-1) W) (dualSteps 1 F) (dualSteps 1 G)
      W F G (stepW ℂ 0) (stepF ℂ 0) (stepF ℂ 0) LinearMap.id where
  mapW n m := by
    by_cases hp : 0 ≤ n + m
    · rw [stepW, ite_eq_left hp]; exact le_top
    rw [stepW, ite_eq_right hp, Submodule.map₂_le]
    intro x hx y hy
    exact (Submodule.mem_bot _).mpr
      ((Submodule.mem_dualAnnihilator _).mp hx y (h.monoW (by omega) hy))
  mapF := dual_ev h.antiF
  mapG := dual_ev h.antiG

lemma dual_piece_orthogonal {i j} {x : Module.Dual ℂ V} {y}
    (hx : x ∈ delignePiece (dualSteps (-1) W) (dualSteps 1 F) (dualSteps 1 G) i)
    (hy : y ∈ delignePiece W F G j) (hne : i + j ≠ 0) :
    x y = 0 := by
  have hm := h.tripleBilinear_eval.map_piece (stepF_anti ..) i j
  have he := delignePiece_step ℂ 0 0 (i+j)
  change i+j ≠ (0,0) at hne
  rw [add_zero, ite_eq_right hne] at he
  rw [he] at hm
  exact (Submodule.mem_bot _).mp (hm (Submodule.apply_mem_map₂ _ hx hy))

/-- Piece projections on the dual are the transposes at the opposite degrees. -/
lemma dual_proj_eval (i) (x : Module.Dual ℂ V) (y : V) :
    h.dual.internal.proj i x y = x (h.internal.proj (-i) y) := by
  refine h.dual.internal.induction x ?_ (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
  intro j z hz
  refine h.internal.induction y ?_ (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
  intro k w hw
  by_cases hij : i = j
  · subst j
    rw [h.dual.internal.proj_same hz]
    by_cases hik : -i = k
    · subst k; rw [h.internal.proj_same hw]
    rw [h.internal.proj_ne hik hw, map_zero]
    exact h.dual_piece_orthogonal hz hw (fun he => hik (neg_eq_of_add_eq_zero_right he))
  rw [h.dual.internal.proj_ne hij hz]
  exact (h.dual_piece_orthogonal hz (h.internal.proj_mem ..)
    (by rw [← sub_eq_add_neg, Ne, sub_eq_zero]; exact Ne.symm hij)).symm

lemma dual_piece (i) :
    delignePiece (dualSteps (-1) W) (dualSteps 1 F) (dualSteps 1 G) i =
      (part (delignePiece W F G) (· ≠ -i)).dualAnnihilator := by
  ext x
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hx y hy
    have := h.dual_proj_eval i x y
    rwa [h.dual.internal.proj_same hx, h.internal.mem_part.mp hy (-i) (not_not.mpr rfl),
      map_zero] at this
  · intro hx
    suffices h.dual.internal.proj i x = x from this ▸ (h.dual.internal.proj_mem i x)
    ext y
    rw [h.dual_proj_eval]
    refine h.internal.induction y ?_ (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
    intro j z hz
    by_cases he : j = -i
    · subst j; rw [h.internal.proj_same hz]
    rw [h.internal.proj_ne (Ne.symm he) hz, map_zero, hx z (le_part _ j he hz)]

end IsOpposed

end OAI.NumberTheory.Transcendence.Groups
