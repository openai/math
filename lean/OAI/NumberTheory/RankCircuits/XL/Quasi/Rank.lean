module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Series
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Dimension bookkeeping and sampling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open Module

variable {M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {d e : ℕ}

structure Thin (M : Type) [AddCommGroup M] [Module ℂ M] (d : ℕ) : Prop where
  finite : FiniteDimensional ℂ M
  rank_le : finrank ℂ M ≤ d

namespace Thin

lemma mono (h : Thin M d) (hle : d ≤ e) : Thin M e :=
  ⟨h.finite,h.rank_le.trans hle⟩

lemma of_injective (h : Thin N d) (f : M →ₗ[ℂ] N) (hf : Function.Injective f) :
    Thin M d := by
  have := h.finite
  exact ⟨FiniteDimensional.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans h.rank_le⟩

lemma of_le {V W : Submodule ℂ M} (h : Thin W d) (hle : V ≤ W) : Thin V d :=
  h.of_injective _ (Submodule.inclusion_injective hle)

lemma map {V : Submodule ℂ M} (h : Thin V d) (f : M →ₗ[ℂ] N) :
    Thin (V.map f) d := by
  have := h.finite
  exact ⟨inferInstance,(Submodule.finrank_map_le f V).trans h.rank_le⟩

lemma sup {V W : Submodule ℂ M} (h : Thin V d) (h' : Thin W e) :
    Thin (↥(V ⊔ W)) (d+e) := by
  have := h.finite
  have := h'.finite
  refine ⟨inferInstance, le_trans ?_ (add_le_add h.rank_le h'.rank_le)⟩
  rw [← V.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right ..

variable {ι : Type}

lemma finSup (s : Finset ι) (V : ι → Submodule ℂ M)
    (h : ∀ i ∈ s, Thin (V i) d) : Thin (↥(s.sup V)) (d*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sup_empty]
      exact ⟨inferInstance,by simp⟩
  | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.mul_succ, add_comm]
      exact (h i (by simp)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma of_probe (s : Finset ι) (test : ι → M →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ i ∈ s, test i x = 0) → x = 0) :
    Thin M s.card := by
  have target : Thin (s → ℂ) s.card := ⟨inferInstance, by simp⟩
  refine target.of_injective (LinearMap.pi fun i => test i) ?_
  rw [injective_iff_map_eq_zero]
  exact fun x hx => h x (fun i hi => congrFun hx ⟨i,hi⟩)

/-- Coordinate pivoting modulo an additive subgroup. Examples `B = ⊥`,
or a p-adic ball and a finite set of probes. -/
lemma sample (h : Thin M d) (test : ι → M →ₗ[ℂ] ℂ) (B : AddSubgroup ℂ)
    (pivot : ∀ x, (∃ i, test i x ≠ 0) →
      ∃ j, test j x ≠ 0 ∧ ∀ i, ∀ c ∈ B, c / test j x * test i x ∈ B) :
    ∃ s : Finset ι, s.card ≤ d ∧
      ∀ x, (∀ i ∈ s, test i x ∈ B) → ∀ i, test i x ∈ B := by
  classical
  induction d using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_cases hall : ∀ x i, test i x = 0
    · exact ⟨∅, by simp, fun x _ i => by rw [hall]; exact B.zero_mem⟩
    push Not at hall
    obtain ⟨y,hy⟩ := hall
    obtain ⟨j,hj,hscale⟩ := pivot y hy
    have := h.finite
    let K := LinearMap.ker (test j)
    have lt : finrank ℂ K < d := by
      refine (Submodule.finrank_lt (s := K) ?_).trans_le h.rank_le
      intro e
      have : y ∈ K := e.symm ▸ Submodule.mem_top
      exact hj this
    obtain ⟨s,card,hs⟩ := ih _ lt (M := K) ⟨inferInstance, le_rfl⟩
      (fun i => (test i).comp K.subtype) (fun x => pivot x)
    refine ⟨insert j s, (Finset.card_insert_le ..).trans (by omega), fun x hx i => ?_⟩
    let z := (test j x / test j y) • y
    have hz (i) : test i z ∈ B := by
      unfold z
      rw [map_smul, smul_eq_mul]
      exact hscale i _ (hx j (Finset.mem_insert_self ..))
    have hk : x - z ∈ K := by
      change test j (x - _ • y) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]
    have he : test i (x-z) ∈ B := hs ⟨x-z,hk⟩ (fun a ha => by
      change test a (x-z) ∈ B
      rw [map_sub]
      exact B.sub_mem (hx a (Finset.mem_insert_of_mem ha)) (hz a)) i
    rw [← sub_add_cancel x z, map_add]
    exact B.add_mem he (hz i)

lemma sample_zero (h : Thin M d) (test : ι → M →ₗ[ℂ] ℂ) :
    ∃ s : Finset ι, s.card ≤ d ∧ ∀ x, (∀ i ∈ s, test i x = 0) → ∀ i, test i x = 0 := by
  simpa using h.sample test ⊥ (fun _ ⟨i,hi⟩ => ⟨i,hi,by simp⟩)

end Thin

/-! As in `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD`, sample higher level forms
by the level-one norm trick; keep track of the number of points. -/

open UpperHalfPlane CongruenceSubgroup ModularForm MatrixGroups


lemma thin_one (k : ℕ) : Thin (ModularForm 𝒮ℒ k) (k+1) := by
  refine ⟨inferInstance,?_⟩
  rcases Nat.even_or_odd k with h|h
  · rw [finrank_eq_of_rank_eq (dimension_level_one k h)]
    split <;> omega
  · have e : Module.rank ℂ (ModularForm 𝒮ℒ k) = ↑(0:ℕ) := by
      rw [Nat.cast_zero]
      exact levelOne_odd_weight_rank_zero (by exact_mod_cast h)
    rw [finrank_eq_of_rank_eq e]
    exact Nat.zero_le _

def indexCost (G : Subgroup (GL (Fin 2) ℝ)) : ℕ :=
  Nat.card (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ)

def mEval (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne] (k : ℤ) (z : ℍ) :
    ModularForm G k →ₗ[ℂ] ℂ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma thin_modular (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne]
    [G.IsFiniteRelIndex 𝒮ℒ] (k : ℕ) :
    Thin (ModularForm G k) (k * indexCost G + 1) := by
  have t := thin_one (k * indexCost G)
  rw [Nat.cast_mul] at t
  obtain ⟨s,hs,ht⟩ := t.sample_zero (mEval _ _)
  refine (Thin.of_probe s (mEval G k) ?_).mono hs
  intro f hf
  have hn : ModularForm.norm 𝒮ℒ f = 0 := by
    ext z
    refine ht (ModularForm.norm 𝒮ℒ f) ?_ z
    intro x hx
    change ModularForm.norm 𝒮ℒ f x = 0
    rw [ModularForm.coe_norm, Finset.prod_apply, Finset.prod_eq_zero_iff]
    use (⟦(1 : 𝒮ℒ)⟧)
    simp [show f x = 0 from hf x hx]
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff ..).mp hn)

lemma thin_hol (n : ℕ) [NeZero n] (w : ℕ) :
    Thin (hol n w) (w * indexCost Γ(n) + 1) := by
  choose val hv using fun x : hol n w => mem_hol.mp x.property
  let ev : hol n w →ₗ[ℂ] ModularForm Γ(n) w :=
    { toFun := val
      map_add' x y := DFunLike.coe_injective
        ((hv (x+y)).unique ((hv x).add (hv y)))
      map_smul' c x := DFunLike.coe_injective
        ((hv (c • x)).unique ((hv x).smul c)) }
  refine (thin_modular _ w).of_injective ev ?_
  intro x y h
  change val x = val y at h
  exact Subtype.ext (((show Shows 1 x (val y) by rw [← h]; exact hv x)).series_unique
    (hv y) one_pos)

lemma thin_qm (n : ℕ) [NeZero n] (w : ℕ) :
    Thin (qm n w) ((w * indexCost Γ(n) + 1) * (w+1)) := by
  let S (i : ℕ) := (hol n (w-2*i)).map (LinearMap.mulLeft ℂ (e2^i))
  have h i : Thin (S i) (w * indexCost Γ(n) + 1) :=
    ((thin_hol n _).map _).mono (by gcongr; exact Nat.sub_le ..)
  have hs := Thin.finSup (Finset.range (w+1)) S (fun i _ => h i)
  rw [Finset.card_range] at hs
  refine hs.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,k,e,g,hg,rfl⟩
  refine (Finset.le_sup (f := S) (Finset.mem_range.mpr (show i < w+1 by omega))) ?_
  exact ⟨g, by rwa [show w-2*i=k by omega], rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
