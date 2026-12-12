module

public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
public import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Finite word generation of algebraic groups

For any family of irreducible subsets through 1, a word of length ≤ dimension
is dominant; a doubled word is surjective in the constructible case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open scoped Pointwise

variable {X : Type} [Group X] [Preaffine X] [RegularMul X]
variable {s t : Set X}

/-! ## Translation -/

theorem ZClosed.smul_left (hs : ZClosed s) (x : X) :
    ZClosed (x • s) := by
  have : x • s = (fun y => x⁻¹ * y) ⁻¹' s := by
    ext y; exact mem_smul_set_iff_inv_smul_mem
  rw [this]
  exact hs.preimage (regular_const.mul regular_id')

section

variable [ZFiniteType X]

theorem ZClosed.smul_eq_of_subset (hs : ZClosed s) (x : X) :
    x • s ⊆ s → x • s = s := by
  refine hs.induction (P := fun s => x • s ⊆ s → x • s = s) ?_
  intro s hs ih h
  by_contra hne
  have e := ih _ (hs.smul_left x) (ssubset_of_subset_of_ne h hne) (smul_set_mono h)
  exact hne (smul_left_cancel x e)

theorem ZClosed.mem_stabilizer_left (hs : ZClosed s) (x : X) :
    x ∈ MulAction.stabilizer X s ↔ ∀ ⦃y⦄, y ∈ s → x * y ∈ s :=
  MulAction.mem_stabilizer_iff.trans
    ((show (_ = _) ↔ _ from ⟨subset_of_eq, hs.smul_eq_of_subset x⟩).trans smul_set_subset_iff)

theorem ZClosed.stabilizer_left (hs : ZClosed s) :
    ZClosed (MulAction.stabilizer X s : Set X) := by
  have : (MulAction.stabilizer X s : Set X) = {x | ∀ y ∈ s, x * y ∈ s} :=
    Set.ext hs.mem_stabilizer_left
  rw [this]
  exact zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
    hs.preimage (regular_id'.mul regular_const)

theorem zSubgroupClosure_subset (ht : ZClosed t) (h1 : 1 ∈ t)
    (h : s * t ⊆ t) :
    (zSubgroupClosure s : Set X) ⊆ t := by
  have h' : zSubgroupClosure s ≤ MulAction.stabilizer X t :=
    zSubgroupClosure_minimal (fun _ hx => (ht.mem_stabilizer_left _).mpr
      (fun _ hy => h (mul_mem_mul hx hy))) ht.stabilizer_left
  intro x hx
  simpa using (ht.mem_stabilizer_left x).mp (h' hx) h1

theorem zSubgroupClosure_subset_zClosure (h1 : 1 ∈ zClosure t)
    (h : s * t ⊆ zClosure t) :
    (zSubgroupClosure s : Set X) ⊆ zClosure t := by
  apply zSubgroupClosure_subset zClosed_zClosure h1
  rw [mul_subset_iff]
  intro x hx
  have : ZClosed ((fun y => x * y) ⁻¹' zClosure t) :=
    zClosed_zClosure.preimage (regular_const.mul regular_id')
  intro y hy
  refine zClosure_minimal ?_ this hy
  exact fun _ h' => h (mul_mem_mul hx h')

theorem coe_zSubgroupClosure_submonoid (S : Submonoid X) :
    (zSubgroupClosure (S : Set X) : Set X) = zClosure (S : Set X) :=
  Subset.antisymm
    (zSubgroupClosure_subset_zClosure (subset_zClosure S.one_mem)
      (mul_subset_iff.mpr (fun _ hx _ hy => subset_zClosure (S.mul_mem hx hy))))
    (zClosure_subset_zSubgroupClosure _)

end

/-! ## Products -/

omit [Preaffine X] [RegularMul X] in
private theorem mul_set_eq_image (s t : Set X) :
    s * t = (fun p : X × X => p.1 * p.2) '' (s ×ˢ t) :=
  (Set.image_prod (· * ·)).symm

theorem ZIrreducible.mul (hs : ZIrreducible s) (ht : ZIrreducible t) :
    ZIrreducible (s * t) := by
  rw [mul_set_eq_image]
  exact (hs.prod ht).image regular_mul

theorem ZConnected.mul (hs : ZConnected s) (ht : ZConnected t) :
    ZConnected (s * t) := by
  rw [mul_set_eq_image]
  exact (hs.prod ht).image regular_mul

theorem ZConstructible.mul [Affine X] (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s * t) := by
  rw [mul_set_eq_image]
  exact ((hs.preimage regular_fst).inter (ht.preimage regular_snd)).image regular_mul

variable {ι : Type*} {u : ι → Set X}

theorem zIrreducible_list_prod (h : ∀ i, ZIrreducible (u i)) (l : List ι) :
    ZIrreducible (l.map u).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil]; exact zIrreducible_singleton
  | cons i _ ih => rw [List.map_cons, List.prod_cons]; exact (h i).mul ih

theorem zConstructible_list_prod [Affine X] (h : ∀ i, ZConstructible (u i)) (l : List ι) :
    ZConstructible (l.map u).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil]; exact zClosed_singleton.zConstructible
  | cons i _ ih => rw [List.map_cons, List.prod_cons]; exact (h i).mul ih

section

omit [Preaffine X] [RegularMul X]

theorem one_mem_list_prod (h : ∀ i, 1 ∈ u i) (l : List ι) :
    1 ∈ (l.map u).prod := by
  induction l with
  | nil => simp
  | cons i _ ih => simpa using mul_mem_mul (h i) ih

theorem list_prod_subset_subgroup {G : Subgroup X} (h : ∀ i, u i ⊆ G) (l : List ι) :
    (l.map u).prod ⊆ G := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil]; exact singleton_subset_iff.mpr G.one_mem
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_subset_iff.mpr fun _ hx _ hy => G.mul_mem (h i hx) (ih hy)

end

omit [RegularMul X] in
theorem list_prod_subset_zSubgroupClosure (u : ι → Set X) (l : List ι) :
    (l.map u).prod ⊆ zSubgroupClosure (⋃ i, u i) :=
  list_prod_subset_subgroup (fun i => (subset_iUnion u i).trans (subset_zSubgroupClosure _)) l

/-! ## Word generation -/

theorem exists_list_prod_dense [ZFiniteType X]
    (h1 : ∀ i, 1 ∈ u i) (hi : ∀ i, ZIrreducible (u i)) :
    ∃ l : List ι, zClosure (l.map u).prod = zSubgroupClosure (⋃ i, u i) ∧
      l.length ≤ zdim (zSubgroupClosure (⋃ i, u i) : Set X) := by
  let S := List.length '' {l : List ι | l.length ≤ zdim (l.map u).prod}
  have hn : S.Nonempty := ⟨_, [], Nat.zero_le _, rfl⟩
  have hb : BddAbove S := by
    refine ⟨zdim (univ : Set X), ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact le_trans hl zdim_le_univ
  obtain ⟨l, (hl : l.length ≤ _), hmax⟩ := Nat.sSup_mem hn hb
  have h1' := one_mem_list_prod h1 l
  have hsub := list_prod_subset_zSubgroupClosure u l
  refine ⟨l, Subset.antisymm (zClosure_minimal hsub (zClosed_zSubgroupClosure _))
    (zSubgroupClosure_subset_zClosure (subset_zClosure h1') ?_), hl.trans (zdim_mono hsub)⟩
  rw [iUnion_mul, iUnion_subset_iff]
  intro i
  apply ((hi i).mul (zIrreducible_list_prod hi l)).subset_zClosure_of_zdim_le
    (subset_mul_right _ (h1 i)) ⟨_, h1'⟩
  by_contra! hlt
  have : (i :: l).length ∈ S := ⟨i :: l, by
    simp only [mem_ofPred_eq, List.length_cons, List.map_cons, List.prod_cons]
    exact hl.trans_lt hlt, rfl⟩
  exact (Nat.lt_irrefl _) (hmax.symm ▸ le_csSup hb this)

variable [RegularInv X] [Affine X]

/-- Finite word surjective onto the generated subgroup.
The word uses no inverses and has length ≤ twice the dimension. -/
theorem exists_list_prod_eq_zSubgroupClosure
    (h1 : ∀ i, 1 ∈ u i) (hi : ∀ i, ZIrreducible (u i)) (hc : ∀ i, ZConstructible (u i)) :
    ∃ l : List ι, (l.map u).prod = (zSubgroupClosure (⋃ i, u i) : Set X) ∧
      l.length ≤ 2 * zdim (zSubgroupClosure (⋃ i, u i) : Set X) := by
  obtain ⟨l, he, hd⟩ := exists_list_prod_dense h1 hi
  refine ⟨l ++ l, ?_, by rw [List.length_append, two_mul]; exact Nat.add_le_add hd hd⟩
  rw [List.map_append, List.prod_append]
  exact (zConstructible_list_prod hc l).mul_self_eq_subgroup
    (list_prod_subset_zSubgroupClosure u l) (subset_of_eq he.symm)

theorem closure_iUnion_eq_zSubgroupClosure
    (h1 : ∀ i, 1 ∈ u i) (hi : ∀ i, ZIrreducible (u i)) (hc : ∀ i, ZConstructible (u i)) :
    Subgroup.closure (⋃ i, u i) = zSubgroupClosure (⋃ i, u i) := by
  obtain ⟨l, he, -⟩ := exists_list_prod_eq_zSubgroupClosure h1 hi hc
  exact le_antisymm (closure_le_zSubgroupClosure _) ((subset_of_eq he.symm).trans
    (list_prod_subset_subgroup (fun i => (subset_iUnion u i).trans Subgroup.subset_closure) l))

theorem zClosed_closure_iUnion
    (h1 : ∀ i, 1 ∈ u i) (hi : ∀ i, ZIrreducible (u i)) (hc : ∀ i, ZConstructible (u i)) :
    ZClosed (Subgroup.closure (⋃ i, u i) : Set X) := by
  rw [closure_iUnion_eq_zSubgroupClosure h1 hi hc]
  exact zClosed_zSubgroupClosure _

theorem zClosed_iSup_connected {G : ι → Subgroup X}
    (hc : ∀ i, ZClosed (G i : Set X)) (hi : ∀ i, ZConnected (G i : Set X)) :
    ZClosed ((⨆ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.iSup_eq_closure]
  exact zClosed_closure_iUnion (fun i => (G i).one_mem)
    (fun i => (hi i).zIrreducible_subgroup) (fun i => (hc i).zConstructible)

theorem zClosed_sup_connected {G H : Subgroup X}
    (hc : ZClosed (G : Set X)) (hi : ZConnected (G : Set X))
    (hc' : ZClosed (H : Set X)) (hi' : ZConnected (H : Set X)) :
    ZClosed ((G ⊔ H : Subgroup X) : Set X) := by
  rw [sup_eq_iSup]
  exact zClosed_iSup_connected (by rintro (_|_) <;> assumption) (by rintro (_|_) <;> assumption)

theorem ZConstructible.zClosed_closure (hc : ZConstructible s)
    (hi : ZIrreducible s) (h1 : 1 ∈ s) :
    ZClosed (Subgroup.closure s : Set X) := by
  simpa only [iUnion_const] using
    zClosed_closure_iUnion (u := fun _ : Unit => s) (fun _ => h1) (fun _ => hi) (fun _ => hc)

theorem ZConstructible.pow_eq_zSubgroupClosure (hc : ZConstructible s)
    (hi : ZIrreducible s) (h1 : 1 ∈ s)
    {n : ℕ} (hn : 2 * zdim (zSubgroupClosure s : Set X) ≤ n) :
    s ^ n = (zSubgroupClosure s : Set X) := by
  obtain ⟨l, he, hd⟩ := exists_list_prod_eq_zSubgroupClosure
    (u := fun _ : Unit => s) (fun _ => h1) (fun _ => hi) (fun _ => hc)
  rw [iUnion_const] at he hd
  rw [List.map_const', List.prod_replicate] at he
  exact Subset.antisymm (Submonoid.pow_subset (S := (zSubgroupClosure s).toSubmonoid)
    (subset_zSubgroupClosure s)) ((subset_of_eq he.symm).trans
      (pow_subset_pow Subset.rfl h1 (hd.trans hn)))

end OAI.NumberTheory.Transcendence.Groups
