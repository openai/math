module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Order.Irreducible

/-! Lie subdirect product graph lemma (P4 `lem:flow-graph`).

Rather than requiring a Lie ring instance on a dependent product, we state this
for any family of Lie maps from a common Lie algebra. For a Lie subalgebra in
a product one uses the restricted projection maps. -/

public section
open Function LieAlgebra

namespace LieHom
variable {R D : Type*} [CommRing R] [LieRing D] [LieAlgebra R D]
variable {L M : Type*} [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

lemma exists_desc {f : D →ₗ⁅R⁆ L} {g : D →ₗ⁅R⁆ M} (hf : Surjective f)
    (h : f.ker ≤ g.ker) :
    ∃ t : L →ₗ⁅R⁆ M, ∀ x : D, t (f x) = g x := by
  choose x hx using (show Surjective f from hf)
  let t : L → M := g ∘ x
  have ht (a : D) : t (f a) = g a := by
    apply sub_eq_zero.mp
    change g (x (f a)) - g a = 0
    rw [← map_sub]
    exact mem_ker.mp <| h <| by rw [mem_ker, map_sub, hx, sub_self]
  exact ⟨{
    toFun := t
    map_add' := by
      intro a b; obtain ⟨a, rfl⟩ := hf a; obtain ⟨b, rfl⟩ := hf b
      rw [← map_add, ht, ht, ht, map_add]
    map_smul' := by
      intro r a; obtain ⟨a, rfl⟩ := hf a
      rw [← map_smul, ht, ht, map_smul]; rfl
    map_lie' := by
      intro a b; obtain ⟨a, rfl⟩ := hf a; obtain ⟨b, rfl⟩ := hf b
      rw [← map_lie, ht, ht, ht, map_lie]
  }, ht⟩

lemma exists_equiv_of_ker_le [IsSimple R L] [IsSimple R M]
    {f : D →ₗ⁅R⁆ L} {g : D →ₗ⁅R⁆ M}
    (hf : Surjective f) (hg : Surjective g)
    (h : f.ker ≤ g.ker) :
    ∃ t : L ≃ₗ⁅R⁆ M, ∀ x : D, t (f x) = g x := by
  obtain ⟨t, ht⟩ := exists_desc hf h
  have hs : Surjective t := by
    intro y
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨_, ht x⟩
  have hi : Injective t := by
    apply t.ker_eq_bot.mp
    apply (IsSimple.eq_bot_or_eq_top _).resolve_right
    intro ht
    apply IsSimple.non_abelian R (L := M)
    constructor
    intro x y
    obtain ⟨a, ha⟩ := hs ⁅x, y⁆
    rw [← ha, ← mem_ker, ht]
    exact LieSubmodule.mem_top _
  exact ⟨LieEquiv.ofBijective t ⟨hi, hs⟩, ht⟩

lemma surjOn_ideal [IsSimple R L] {f : D →ₗ⁅R⁆ L} (hf : Surjective f)
    {I : LieIdeal R D} (h : ¬ I ≤ f.ker) (a : L) :
    ∃ x ∈ I, f x = a := by
  have top := (IsSimple.eq_bot_or_eq_top (LieIdeal.map f I)).resolve_left (fun e =>
    h (fun _ hx => mem_ker.mpr (by
      have := LieIdeal.mem_map (f := f) hx
      simpa only [e, LieSubmodule.mem_bot] using this)))
  obtain ⟨x, rfl⟩ := LieIdeal.mem_map_of_surjective hf (top.symm ▸ LieSubmodule.mem_top a)
  exact ⟨x, x.2, rfl⟩

lemma infPrime_ker [IsSimple R L] {f : D →ₗ⁅R⁆ L} (hf : Surjective f) :
    InfPrime f.ker := by
  refine ⟨?_, ?_⟩
  · intro h
    apply IsSimple.non_abelian R (L := L)
    constructor
    intro x y
    obtain ⟨a, ha⟩ := hf ⁅x, y⁆
    rw [← ha]
    exact mem_ker.mp <| h le_top (LieSubmodule.mem_top a)
  · intro I J h
    by_contra! h'
    apply IsSimple.non_abelian R (L := L)
    constructor
    intro x y
    obtain ⟨x, hx, rfl⟩ := surjOn_ideal hf h'.1 x
    obtain ⟨y, hy, rfl⟩ := surjOn_ideal hf h'.2 y
    rw [← map_lie]
    exact mem_ker.mp <| h ⟨lie_mem_left _ _ _ _ _ hx, lie_mem_right _ _ _ _ _ hy⟩

variable {ι : Type*} [Finite ι] {A : ι → Type*}
  [∀ i, LieRing (A i)] [∀ i, LieAlgebra R (A i)] [∀ i, IsSimple R (A i)]

/-- P4 `lem:flow-graph`: a proper subdirect product must identify some pair. -/
theorem exists_graph (f : ∀ i, D →ₗ⁅R⁆ (A i))
    (hne : ¬ Surjective (fun x i => f i x))
    (hs : ∀ i, Surjective (f i)) :
    ∃ i j, i ≠ j ∧ ∃ e : A i ≃ₗ⁅R⁆ A j, ∀ x : D, e (f i x) = f j x := by
  classical
  let := Fintype.ofFinite ι
  by_contra! hb
  apply hne
  intro a
  have (i : ι) := surjOn_ideal (hs i)
    (I := (Finset.univ.erase i).inf (fun j => (f j).ker)) (by
      intro h
      obtain ⟨j, hj, le⟩ := (infPrime_ker (hs i)).finset_inf_le.mp h
      obtain ⟨e, he⟩ := exists_equiv_of_ker_le (hs j) (hs i) le
      obtain ⟨x, hx⟩ := hb j i (Finset.mem_erase.mp hj).1 e
      exact hx (he x)) (a i)
  choose x hx hf using this
  refine ⟨∑ i, x i, funext fun i => ?_⟩
  dsimp
  rw [map_sum, Fintype.sum_eq_single i, hf]
  intro j h
  exact mem_ker.mp <| Finset.inf_le (f := fun i => (f i).ker)
    (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ i⟩) (hx j)

end LieHom
