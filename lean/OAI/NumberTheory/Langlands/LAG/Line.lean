module

public import OAI.NumberTheory.Langlands.LAG.Linear
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Lines and a principal-ideal argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Set

variable {k : Type} [Field k]

section Scalar
open Polynomial

lemma Regular.exists_polynomial {f : k → k} (hf : Regular k f) :
    ∃ p : Polynomial k, ∀ x, p.eval x = f x := by
  let g : Polynomial k →ₐ[k] (k → k) := AlgHom.pi fun x => aeval x
  have sub : coord k k ≤ g.range := by
    refine Algebra.adjoin_le (singleton_subset_iff.mpr ⟨X, ?_⟩)
    exact funext fun x => aeval_X x
  obtain ⟨p, rfl⟩ := sub hf.mem
  exact ⟨p, fun x => by rw [← coe_aeval_eq_eval]; rfl⟩

lemma zDense_of_infinite {s : Set k} (h : s.Infinite) : ZDense k s := by
  refine zDense_iff_regular.mpr fun f hf hz x => ?_
  obtain ⟨p, hp⟩ := hf.exists_polynomial
  have eq : p = 0 :=
    p.eq_zero_of_infinite_isRoot (h.mono fun y hy => (hp y).trans (hz _ hy))
  rw [← hp, eq, eval_zero]

lemma zIrred_scalar [Infinite k] : ZIrred k (univ : Set k) where
  nonempty := univ_nonempty
  subset_or ha hb h := by
    exact (infinite_union.mp (infinite_univ.mono h)).imp
      (fun hi _ _ => ha ((zDense_of_infinite hi).mem_zClosure _))
      (fun hi _ _ => hb ((zDense_of_infinite hi).mem_zClosure _))

lemma zDense_ne_zero [Infinite k] : ZDense k {x : k | x ≠ 0} :=
  zDense_of_infinite ((finite_singleton _).infinite_compl)

end Scalar

section Principle

variable [IsAlgClosed k]
variable {X : Type*} [Coord k X] [Affine k X]

private lemma principal_aux {R : Type*} [CommRing R] [IsNoetherianRing R]
    {a b c : Ideal R} (ha : a.IsPrime) (hb : b.IsPrime) (hc : c.IsPrime)
    (hab : a < b) (hbc : b < c) (q : R) (rad : c = (Ideal.span {q}).radical) : False := by
  let I := Ideal.span ({q} : Set R)
  have princ : Submodule.IsPrincipal I := ⟨q, rfl⟩
  have upper : c.height ≤ 1 := by
    apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I
    refine ⟨⟨hc, Ideal.le_radical.trans rad.ge⟩, ?_⟩
    rintro J ⟨hJ, hIJ⟩ -
    exact rad.le.trans ((Ideal.radical_mono hIJ).trans hJ.radical.le)
  have l₁ := Ideal.height_add_one_le_of_lt_of_isPrime hab
  have l₂ := Ideal.height_add_one_le_of_lt_of_isPrime hbc
  have l : 1 ≤ b.height := le_add_self.trans l₁
  exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) ((add_le_add_left l _).trans (l₂.trans upper))

-- In an irreducible affine, a principal point cannot be strictly contained in
-- a proper closed irreducible subset.
lemma ZIrred.eq_univ_of_point_cut
    (hir : ZIrred k (univ : Set X))
    {x : X} {p : X → k} (hp : Regular k p) (cut : ∀ y, p y = 0 ↔ y = x)
    {s : Set X} (hs : ZClosed k s) (hs' : ZIrred k s) (hx : ({x} : Set X) ⊂ s) :
    s = univ := by
  let := isNoetherianRing_coord k X
  let q : coord k X := ⟨p, hp.mem⟩
  let I := Ideal.span ({q} : Set (coord k X))
  have locus : zLocus I = {x} := by
    ext y
    constructor
    · intro hy
      exact (cut y).mp (hy q (Ideal.subset_span (mem_singleton q)))
    · intro hy
      have : I ≤ RingHom.ker (point k y) :=
        Ideal.span_le.mpr (singleton_subset_iff.mpr (show point k y q = 0 from (cut y).mpr hy))
      exact fun _ hf => this hf
  have rad : vanIdeal k {x} = I.radical := (congrArg (vanIdeal k) locus.symm).trans vanIdeal_zLocus
  by_contra sne
  exact principal_aux hir.prime hs'.prime zIrred_singleton.prime
    (vanIdeal_lt hs (ssubset_iff_subset_ne.mpr ⟨subset_univ s, sne⟩))
    (vanIdeal_lt zClosed_singleton hx) q rad

end Principle

lemma ZIrred.subset_line {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Coord k V] [LinearCoord k V] [IsAlgClosed k] [Infinite k]
    {s : Set V} (hir : ZIrred k s) (hs : ZClosed k s)
    {p : V → k} (hp : Regular k p) (cut : ∀ y ∈ s, p y = 0 ↔ y = 0)
    {x : V} (hx : x ≠ 0) (line : ∀ c : k, c • x ∈ s) :
    ∀ y ∈ s, ∃ c : k, c • x = y := by
  let f (c : k) : s := ⟨c • x, line c⟩
  have hf : Regular k f := regular_subtype_iff.mpr (regular_id.smul regular_const)
  have closed : ZClosed k (Set.range f) := by
    have eq : Set.range f = Subtype.val ⁻¹' (Submodule.span k {x} : Set V) := by
      ext y
      rw [mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact exists_congr fun c => Subtype.ext_iff
    rw [eq]
    exact (zClosed_submodule k _).preimage regular_subtype_val
  have f0 : (f 0).val = 0 := zero_smul k _
  have proper : {f 0} ⊂ Set.range f := by
    refine ⟨singleton_subset_iff.mpr (mem_range_self _), fun h => ?_⟩
    have e : f 1 = f 0 := h (mem_range_self _)
    exact hx ((one_smul k _).symm.trans ((congrArg Subtype.val e).trans f0))
  have := LinearCoord.affine k V
  have := hs.affine
  have eq : Set.range f = univ :=
    (zIrred_univ_subtype_iff.mpr hir).eq_univ_of_point_cut
      (hp.comp regular_subtype_val) (fun y => (cut y y.property).trans
        (by rw [Subtype.ext_iff, f0])) closed (zIrred_scalar.range hf) proper
  intro y hy
  obtain ⟨c, hc⟩ := eq.ge (mem_univ (⟨y, hy⟩ : s))
  exact ⟨c, congrArg Subtype.val hc⟩

end OAI.NumberTheory.Langlands.LAG
