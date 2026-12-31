module

public import OAI.NumberTheory.Langlands.BZ.RankTwo
public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.BZRay
import OAI.NumberTheory.Langlands.BZ.Unlinked
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.SmRep.Conjugate

/-!
# Strict half bound at a spherical witness

An elementary consequence of segment classification, product invariant
forms and the binary Jacquet module; avoids unitary classification.
We prove it for any singleton rank-one block of a generic unitary.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (K) in
def SplitsUnitary : Prop :=
  ∀ {a b : ℕ} (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)), π.Irred → τ.Irred →
    π.conjugate.IsIso π.dual → τ.conjugate.IsIso τ.dual →
    (prodAt rfl π τ).Irred → (prodAt rfl π τ).Unitarizable → π.Unitarizable

variable [Classification K]

private lemma hermitian (x : Irr K) (h : x.blocks.map Seg.hermDual = x.blocks) :
    x.rep.conjugate.IsIso x.rep.dual := by
  have e : x.dual.conjugate = x :=
    show x.hermDual = x from Irr.blocks_injective ((Irr.blocks_hermDual x).trans h)
  apply (Irr.ofRep_eq_ofRep_iff x.irred.conjugate x.irred_dual).mp
  rw [← Irr.conjugate_ofRep x.irred, ← Irr.dual_ofRep x.irred, x.ofRep_rep]
  exact (congrArg Irr.conjugate e).symm.trans (Irr.conjugate_conjugate _)

private lemma subblocks (hs : SplitsUnitary K) (x y : Irr K)
    (hu : x.rep.Unitarizable) (hg : x.Generic)
    (h : y.blocks ≤ x.blocks) (hh : y.blocks.map Seg.hermDual = y.blocks) :
    y.rep.Unitarizable := by
  obtain ⟨m, hm⟩ := exists_add_of_le h
  let z := Irr.ofBlocks m
  have e : y.blocks + z.blocks = x.blocks := by rw [Irr.blocks_ofBlocks, ← hm]
  have hz : z.blocks.map Seg.hermDual = z.blocks := by
    have hx := x.map_blocks_hermDual hu
    rwa [← e, Multiset.map_add, hh, add_right_inj] at hx
  obtain ⟨hi, he⟩ := Classification.prodAt_unlinked (by
    rw [y.ofRep_rep, z.ofRep_rep, e]; exact hg.unlinked) rfl y.irred z.irred
  rw [y.ofRep_rep, z.ofRep_rep, e] at he
  apply hs _ _ y.irred z.irred (hermitian _ hh) (hermitian _ hz) hi
    ((Irr.isIso_ofRep hi).unitarizable_iff.mp _)
  rwa [Irr.blocks_injective he]

variable [RankTwo K]

private lemma pair_bound (π : SmRep (MGL 2 K)) (hi : π.Irred) (hu : π.Unitarizable)
    (x y : Letter K) (hr : x.rank = 1)
    (hs : (Irr.ofRep π).support = {x, y}) (hl : x.toSeg.Unlinked y.toSeg) :
    -(1 / 2) ≤ x.exp := by
  have h := eigenvalue_bound_unitary 1 1 rfl hu (BasicTheory.admissible hi)
    (norm_uniformizer_lt_one K).le (RankTwo.jacquet_two_eigenvalue hi hs hl _)
  have hm : (modulus K (uniformizer K) : ℝ) < 1 := by
    rw [coe_modulus_uniformizer]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_resCard K)
  rw [LocalChar.norm_apply, Real.rpow_le_rpow_left_iff_of_base_lt_one
    (LocalChar.modulus_pos ..) hm, ← Letter.exp_ofChar, Letter.ofChar_central hr] at h
  simpa using h

omit [LocalFld K] [IsUltrametricDist K] [Classification K] [RankTwo K] in
private lemma unitary_repAt {n : ℕ} (x : Irr K) (e : x.rank = n)
    (hu : x.rep.Unitarizable) : (x.repAt e).Unitarizable := by subst n; exact hu

private lemma pair_bound' (x y : Letter K) (hr : x.rank = 1) (hr' : y.rank = 1)
    (z : Irr K) (e : z.blocks = x.toSeg ::ₘ {y.toSeg})
    (hu : z.rep.Unitarizable) (hl : x.toSeg.Unlinked y.toSeg) :
    -(1 / 2) ≤ x.exp := by
  have r : z.rank = 2 := by
    rw [← z.sum_blocks_rank, e, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, Letter.rank_toSeg, Letter.rank_toSeg, hr, hr']
  refine pair_bound _ (z.irred_repAt r) (unitary_repAt z _ hu) x y hr ?_ hl
  have e' : z.blocks = ({x, y} : Multiset _).map Letter.toSeg := by
    change _ = Multiset.map _ (x ::ₘ {y})
    rw [Multiset.map_cons, Multiset.map_singleton, e]
  rw [Irr.ofRep_repAt, ← Irr.expand_blocks, e', expand_map_toSeg]

omit [RankTwo K] in
private lemma paired (x : Irr K) (hu : x.rep.Unitarizable) (l : Letter K)
    (h : l.toSeg ∈ x.blocks) :
    l.hermDual.toSeg ∈ x.blocks := by
  rw [← x.map_blocks_hermDual hu]
  exact Multiset.mem_map.mpr ⟨_, h, rfl⟩

private lemma lower (hs : SplitsUnitary K) (x : Irr K) (hu : x.rep.Unitarizable)
    (hg : x.Generic) (l : Letter K) (h : l.toSeg ∈ x.blocks) (hr : l.rank = 1) :
    -(1 / 2) < l.exp := by
  by_contra! he
  have h' := paired x hu l h
  have hl := hg.unlinked _ h _ h'
  let y := Irr.ofBlocks (l.toSeg ::ₘ {l.hermDual.toSeg})
  have e : y.blocks = l.toSeg ::ₘ {l.hermDual.toSeg} := Irr.blocks_ofBlocks _
  have ne : l.hermDual.toSeg ≠ l.toSeg := by
    intro eq
    have : -l.exp = l.exp := congrArg Seg.exp eq
    linarith
  have hy : y.rep.Unitarizable := by
    apply subblocks hs x y hu hg
    · obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem h
      rw [hm] at h'
      rw [e, hm, Multiset.cons_le_cons_iff, Multiset.singleton_le]
      exact (Multiset.mem_cons.mp h').resolve_left ne
    · rw [e]
      change (l.toSeg ::ₘ {l.toSeg.hermDual}).map _ = _
      rw [Multiset.map_cons, Multiset.map_singleton, Seg.hermDual_hermDual]
      exact Multiset.cons_swap _ _ _
  have b := pair_bound' _ _ hr (show l.hermDual.rank = 1 from hr) y e hy hl
  apply ((unlinked_toSeg_iff _ _).mp hl).1
  refine Letter.ext rfl ?_
  rw [Letter.exp_shift, Letter.exp_hermDual]
  linarith

/-- A singleton rank-one block in a generic unitary irreducible has exponent
of absolute value strictly less than 1/2. -/
theorem exponent_bound (hs : SplitsUnitary K) (x : Irr K) (hu : x.rep.Unitarizable)
    (hg : x.Generic) (l : Letter K) (h : l.toSeg ∈ x.blocks) (hr : l.rank = 1) :
    |l.exp| < 1 / 2 :=
  abs_lt.mpr ⟨lower hs x hu hg l h hr,
    neg_lt_neg_iff.mp (lower hs x hu hg l.hermDual (paired x hu l h) hr)⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
