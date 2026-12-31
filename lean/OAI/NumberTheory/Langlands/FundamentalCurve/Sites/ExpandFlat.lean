module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Expand
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open TensorProduct

variable {R S X Y X' Y' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
  [AddCommGroup X'] [AddCommGroup Y'] [Module R X'] [Module R Y']
  [Module S X'] [Module S Y'] [IsScalarTower R S X'] [IsScalarTower R S Y']
  {p : X →ₗ[R] X'} {q : Y →ₗ[R] Y'} {x' : X'}

theorem expand_top (hp : IsBaseChange S p) : expand S p (⊤ : Submodule R X) = ⊤ := by
  apply top_unique
  rintro x' -
  obtain ⟨t, rfl⟩ := hp.equiv.surjective x'
  induction t with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul s x =>
    rw [hp.equiv_tmul]
    exact Submodule.smul_mem _ _ (mem_expand _ _ trivial)

variable [Module.Flat R S]

theorem mem_expand_ker (hq : IsBaseChange S q)
    (f : X →ₗ[R] Y) (f' : X' →ₗ[S] Y')
    (comm : ∀ x, f' (p x) = q (f x))
    (hx : x' ∈ expand S p (⊤ : Submodule R X)) (hk : f' x' = 0) :
    x' ∈ expand S p f.ker := by
  have h : expand S p (⊤ : Submodule R X) ≤ (p.liftBaseChange S).range :=
    expand_le.mpr fun x _ => ⟨1 ⊗ₜ[R] x, by simp⟩
  obtain ⟨t, rfl⟩ := h hx
  have square (z : S ⊗[R] X) :
      hq.equiv (f.lTensor S z) = f' (p.liftBaseChange S z) := by
    induction z with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul => rw [LinearMap.lTensor_tmul, hq.equiv_tmul,
        LinearMap.liftBaseChange_tmul, map_smul, comm]
  have ht : f.lTensor S t = 0 := hq.equiv.injective (by rw [square, hk, map_zero])
  clear hk hx
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact S f.exact_subtype_ker_map t).mp ht
  clear ht
  induction z with
  | add _ _ hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | tmul s x =>
    rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul]
    exact Submodule.smul_mem _ _ (mem_expand _ _ x.2)

theorem expand_inf_comap (hq : IsBaseChange S q)
    (p : X →ₗ[R] X') (f : X →ₗ[R] Y) (f' : X' →ₗ[S] Y')
    (comm : ∀ x, f' (p x) = q (f x)) (M : Submodule R X) (N : Submodule R Y) :
    expand S p (M ⊓ N.comap f) = expand S p M ⊓ (expand S q N).comap f' := by
  refine le_antisymm (expand_le.mpr ?_) ?_
  · rintro x ⟨hx, hk⟩
    refine ⟨mem_expand _ _ hx, ?_⟩
    change f' (p x) ∈ expand S q N
    rw [comm]
    exact mem_expand _ _ hk
  rintro x' ⟨hx, hk⟩
  let d : M × N →ₗ[R] Y := (f.comp M.subtype).coprod (-N.subtype)
  let d' : X' × Y' →ₗ[S] Y' := f'.coprod (-LinearMap.id)
  let P := (p.comp M.subtype).prodMap (q.comp N.subtype)
  let W := expand S P (⊤ : Submodule R (M × N))
  have hw : (x', f' x') ∈ W := by
    have l : expand S p M ≤ W.comap (LinearMap.inl S X' Y') := by
      refine expand_le.mpr (fun x h => ?_)
      change (p x, 0) ∈ W
      rw [← q.map_zero]
      exact mem_expand S P (show ((⟨x,h⟩, 0) : M × N) ∈ _ from Submodule.mem_top)
    have r : expand S q N ≤ W.comap (LinearMap.inr S X' Y') := by
      refine expand_le.mpr (fun y h => ?_)
      change (0, q y) ∈ W
      rw [← p.map_zero]
      exact mem_expand S P (show ((0, ⟨y,h⟩) : M × N) ∈ _ from Submodule.mem_top)
    have h : (x', 0) + (0, f' x') ∈ W := W.add_mem (l hx) (r hk)
    simpa using h
  have h : expand S P d.ker ≤
      (expand S p (M ⊓ N.comap f)).comap (LinearMap.fst ..) := by
    apply expand_le.mpr
    rintro ⟨x, y⟩ e
    have he : f x = y := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact e)
    have hk' : f x ∈ N := he ▸ y.2
    exact mem_expand S p (show x.val ∈ M ⊓ N.comap f from ⟨x.2, hk'⟩)
  refine h (mem_expand_ker hq d d' ?_ hw ?_)
  · rintro ⟨x, y⟩
    change f' (p x) + -q y = q (f x + -y.val)
    rw [comm, map_add, map_neg]
  · exact add_neg_cancel _

theorem expand_comap (hp : IsBaseChange S p) (hq : IsBaseChange S q)
    (f : X →ₗ[R] Y) (f' : X' →ₗ[S] Y')
    (comm : ∀ x, f' (p x) = q (f x)) (N : Submodule R Y) :
    expand S p (N.comap f) = (expand S q N).comap f' := by
  simpa only [expand_top hp, top_inf_eq] using expand_inf_comap hq p f f' comm ⊤ N

theorem expand_inf (hp : IsBaseChange S p) (M N : Submodule R X) :
    expand S p (M ⊓ N) = expand S p M ⊓ expand S p N :=
  expand_inf_comap hp p .id .id (fun _ => rfl) M N

theorem expand_iInf (hp : IsBaseChange S p) {ι : Type*} [Finite ι]
    (M : ι → Submodule R X) :
    expand S p (⨅ i, M i) = ⨅ i, expand S p (M i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, expand S p (s.inf M) = s.inf (fun i => expand S p (M i)) by
    simpa [Finset.inf_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [expand_top hp]
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, expand_inf hp, ih]

private theorem colon_eq (M : Submodule R X) (x : X) :
    M.colon {x} = M.comap (LinearMap.toSpanSingleton R X x) :=
  Submodule.ext (fun _ => Submodule.mem_colon_singleton)

theorem map_colon_eq (hp : IsBaseChange S p) (M : Submodule R X) (x : X) :
    (M.colon {x}).map (algebraMap R S) = (expand S p M).colon {p x} := by
  change expand S (Algebra.linearMap R S) (M.colon {x}) = _
  rw [colon_eq, colon_eq]
  apply expand_comap (IsBaseChange.linearMap R S) hp
  intro r
  change algebraMap R S r • p x = p (r • x)
  rw [map_smul, algebraMap_smul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
