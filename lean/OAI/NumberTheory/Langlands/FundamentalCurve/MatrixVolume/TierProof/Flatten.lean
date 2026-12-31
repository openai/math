module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tip

/-! Reindex and flatten leaf expansions and shortenings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace TierProof

open Tip Rows

variable (L : Laws A a V)

lemma herm_leaves [Fintype ι] (hd : Herm A D) (a : ℝ) (N : ι → ℕ) :
    Herm A (leaves a N D) := by
  classical
  rw [leaves_eq]
  exact (bound_many A le_rfl).ok.herm (hd.sub Herm.one) _

lemma herm_shorten (hd : Herm A D) (a : ℝ) {k : ℕ} (e : Fin k ↪ ι)
    (j : Fin k) (r : Sq n Unit) : Herm A (shorten a D e j r) :=
  (hd.submatrix _).bump ..

def splitCopies {u : κ → ι} {v : τ → ι} (he : Function.Bijective (Sum.elim u v))
    (N : ι → ℕ) :
    Copies (N ∘ u) ⊕ Copies (N ∘ v) ≃ Copies N :=
  (Equiv.sumSigmaDistrib (fun i => Fin (N (Sum.elim u v i)))).symm.trans
    (Equiv.sigmaCongr (Equiv.ofBijective _ he) (fun _ => Equiv.refl _))

lemma embedRows {σ : Type} {f : ι → σ} (hf : Function.Injective f) (e : κ ↪ σ)
    (hr : range e = range f) :
    ∃ g : κ ≃ ι, ∀ j, e j = f (g j) := by
  have : ∀ j, ∃ i, f i = e j := fun j => show e j ∈ range f from hr ▸ (mem_range_self _ : e j ∈ range e)
  choose g hg using this
  have hinj : Function.Injective g := fun _ _ h =>
    e.injective ((hg _).symm.trans ((congrArg f h).trans (hg _)))
  have hsur : Function.Surjective g := by
    intro i
    obtain ⟨j,hj⟩ : f i ∈ range e := hr.symm ▸ mem_range_self _
    exact ⟨j,hf ((hg j).trans hj)⟩
  exact ⟨Equiv.ofBijective g ⟨hinj,hsur⟩,fun j => (hg j).symm⟩

lemma group (m : ι → ℕ) (p : Copies m → ℕ) (q : ι → ℕ)
    (h : ∀ i, p i = q i.1) :
    ∃ e : Copies (m*q) ≃ Copies p, ∀ x, (e x).1.1 = x.1 := by
  have : p = fun i => q i.1 := funext h
  subst p
  exact ⟨(Equiv.sigmaCongrRight (fun _ =>
    finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd ..).symm)).trans
    (Equiv.sigmaAssoc (fun i (_ : Fin (m i)) => Fin (q i))).symm, fun _ => rfl⟩

lemma align {m q : κ → ℕ} {N : ι → ℕ} {u : Copies m → ι} {v : τ → ι}
    (he : Function.Bijective (Sum.elim u v)) (h : ∀ i, N (u i) = q i.1)
    (i : κ) {k : ℕ} (e : Fin k ↪ Copies N)
    (hp : ∀ x, x ∈ range e ↔ ∃ j, x.1 = u ⟨i,j⟩) :
    ∃ hk : k = (m*q) i, ∃ g : Copies (m*q) ≃ Copies (N ∘ u),
      (∀ x, (g x).1.1 = x.1) ∧
      ∀ j, e j = splitCopies he N (.inl (g ⟨i,Fin.cast hk j⟩)) := by
  classical
  obtain ⟨g,hg⟩ := group m (N ∘ u) q h
  let f (j : Fin ((m*q) i)) := splitCopies he N (.inl (g ⟨i,j⟩))
  have hf : Function.Injective f :=
    (splitCopies he N).injective.comp (Sum.inl_injective.comp
      (g.injective.comp (by exact sigma_mk_injective)))
  have hr : range e = range f := by
    ext x
    rw [hp]
    constructor
    · rintro ⟨j,hj⟩
      rcases x with ⟨l,x⟩
      change l = u _ at hj
      subst l
      obtain ⟨⟨i',y⟩,hy⟩ := g.surjective ⟨⟨i,j⟩,x⟩
      have heq := hg ⟨i',y⟩

      rw [hy] at heq
      change i = i' at heq
      subst i'
      exact ⟨y,congrArg (fun z => splitCopies he N (.inl z)) hy⟩
    · rintro ⟨j,rfl⟩
      change ∃ j', u (g ⟨i,j⟩).1 = u ⟨i,j'⟩
      have := hg ⟨i,j⟩
      generalize g ⟨i,j⟩ = y at *
      rcases y with ⟨⟨i',x⟩,_⟩
      change i' = i at this
      subst i'
      exact ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := embedRows hf e hr
  have hk : k = (m*q) i := by simpa using Fintype.card_congr z
  subst k
  refine ⟨rfl,(Equiv.sigmaCongrRight (Function.update (fun _ => Equiv.refl _) i z)).trans g,
    fun _ => hg _, fun j => ?_⟩
  rw [hz,Equiv.trans_apply,Equiv.sigmaCongrRight_apply]
  simp [f]

private lemma buds_sub (m : ι → ℕ) [DecidableEq (Copies m)] [DecidableEq ι]
    (D : Sq n ι) : buds m D - 1 = of fun i j =>
      (Real.sqrt (m i.1) * Real.sqrt (m j.1))⁻¹ • (D - 1) i.1 j.1 := by
  rw [buds, sub_eq_iff_eq_add, add_comm]
  congr!

lemma flatten {m q : ι → ℕ} {p : Copies m → ℕ} (h : ∀ i, p i = q i.1)
    (g : Copies (m*q) ≃ Copies p) (hg : ∀ x, (g x).1.1 = x.1) (D : Sq n ι) (a : ℝ) :
    (leaves a p (buds m D)).submatrix g g = leaves a (m*q) D := by
  classical
  ext i j : 1
  simp only [leaves, buds_sub, submatrix_apply, Matrix.add_apply, of_apply,
    h,hg,smul_smul, Pi.mul_apply, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  congr! 1
  · by_cases he : i=j <;> simp [base,he]
  · congr 1; ring

abbrev last {k : ℕ} (e : Fin k ↪ ι) (j : Fin k) : KeptBy e j :=
  ⟨e j, fun _ h => (e.injective h.symm).le⟩

lemma bump_sub {f : κ → ι} (hf : Function.Injective f) {x : κ} {y : ι} (he : f x = y)
    (D : Sq n ι) (a b : ℝ) :
    (bump a D y b).submatrix f f = bump a (D.submatrix f f) x b := by
  classical
  subst y
  ext i j : 1
  simp [bump,single,hf.eq_iff]

include L in
lemma short_group [Fintype ι] {T : Sq n κ} {k : κ → ℕ} (hd : Herm A D)
    (g : Copies k ≃ ι) (h : D.submatrix g g = leaves a k T)
    (i : κ) (e : Fin (k i) ↪ ι) (he : ∀ j, e j = g ⟨i,j⟩)
    (j : Fin (k i)) (r : Sq n Unit) :
    V.v (shorten a D e j r) = V.v (shortened a k T r i j) := by
  classical
  let g' : Kept k i j ≃ KeptBy e j :=
    g.subtypeEquiv (by
      intro x
      simp only [he,g.injective.eq_iff]
      constructor
      · rintro hx j rfl
        exact hx rfl
      · rcases x with ⟨l,x⟩
        rintro hx (he : l=i)
        subst l
        exact hx x rfl)
  have hlast : g' ⟨⟨i,j⟩,fun _ => le_rfl⟩ = last e j := Subtype.ext (he j).symm
  rw [← L.perm g' (herm_shorten hd a e j r),shorten,
      bump_sub g'.injective hlast,shortened,← h]
  rfl

end TierProof
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
