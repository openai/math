module

public import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticContinuation
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient

/-!
# Complex L-function order and leading coefficient

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter Set
open scoped Classical Topology

namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

open Euler

variable (s : ℂ)

def ordL : ℤ := (meromorphicOrderAt (A.complexL S) s).untopD 0

abbrev leadL : ℂ := meromorphicTrailingCoeffAt (A.complexL S) s

variable [ComplexTheory]

lemma complexL_nf : MeromorphicNFAt (A.complexL S) s := A.complexL_meromorphicNFOn S trivial

lemma complexL_mero : MeromorphicAt (A.complexL S) s := (A.complexL_nf S s).meromorphicAt

@[simp] lemma complexL_null : (null qbar (GK K)).complexL S = 1 :=
  (isComplexL _ S).unique (IsComplexL.null S)

namespace Euler

lemma complex_congr (h : A.character = B.character) : A.complexL S = B.complexL S :=
  ((A.isComplexL S).congr h).unique (B.isComplexL S)

lemma complex_ind (V : Artin qbar (GK L)) (e : K ≤ L) :
    (V.ind e).complexL S = V.complexL (overPlaces (inc e) S) :=
  (isComplexL _ S).unique (IsComplexL.ind V e (V.isComplexL _))

lemma complex_char [CFT.Reciprocity] [Thesis.LTheory.{0}]
    {χ : CFT.GalChar K} {ψ : CFT.Hecke K} (h : CFT.Match χ ψ) :
    χ.toArtin.complexL S = ψ.L S :=
  (isComplexL _ S).unique (IsComplexL.char S h)

end Euler

lemma isMultiplicative_complexL {s : ℂ} (hs : 1 < s.re) :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.complexL S s) where
  base := by rw [complexL_null]; rfl
  congr e := by rw [complex_congr _ _ S e]
  prod A B := ((A.prod B).isComplexL S).hasProd hs |>.unique
    (hasProd_prod ((A.isComplexL S).hasProd hs) ((B.isComplexL S).hasProd hs))

lemma complexL_prod_nhds :
    (A.prod B).complexL S =ᶠ[𝓝[≠] s] A.complexL S * B.complexL S :=
  Thesis.mero_eq ((A.prod B).complexL_meromorphicNFOn S).meromorphicOn
    ((A.complexL_meromorphicNFOn S).meromorphicOn.mul (B.complexL_meromorphicNFOn S).meromorphicOn)
    (near_two.mono fun _ hs => (isMultiplicative_complexL S hs).prod A B) s

lemma order_complexL_ne_top : meromorphicOrderAt (A.complexL S) s ≠ ⊤ := by
  have h2 := (A.complexL_nf S 2).meromorphicOrderAt_eq_zero_iff.mpr
    (A.complexL_ne_zero S (by norm_num))
  exact (A.complexL_meromorphicNFOn S).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) trivial (by simp [h2])

lemma ordL_eq : meromorphicOrderAt (A.complexL S) s = (A.ordL S s : WithTop ℤ) := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp (A.order_complexL_ne_top S s)
  simp [ordL, ← hn]

lemma leadL_ne : A.leadL S s ≠ 0 :=
  (A.complexL_mero S s).meromorphicTrailingCoeffAt_ne_zero (A.order_complexL_ne_top S s)

lemma complexL_val_ne_iff : A.complexL S s ≠ 0 ↔ A.ordL S s = 0 := by
  rw [← (A.complexL_nf S s).meromorphicOrderAt_eq_zero_iff,ordL_eq,WithTop.coe_eq_zero]

lemma leadL_val (hne : A.complexL S s ≠ 0) : A.leadL S s = A.complexL S s :=
  (analytic_of_ne_zero (A.complexL_nf S s) hne).meromorphicTrailingCoeffAt_of_ne_zero hne

lemma complexL_val :
    A.complexL S s = if A.ordL S s = 0 then A.leadL S s else 0 := by
  simp only [← complexL_val_ne_iff]
  split
  · exact (leadL_val _ _ _ (by assumption)).symm
  · exact not_not.mp (by assumption)

lemma isAdditive_ordL :
    IsAdditive (fun A : Artin qbar (GK K) => A.ordL S s) where
  base := by rw [← complexL_val_ne_iff, complexL_null]; exact one_ne_zero
  congr e := by rw [ordL,ordL,complex_congr _ _ S e]
  prod A B := WithTop.coe_injective (by
    rw [← ordL_eq, meromorphicOrderAt_congr (A.complexL_prod_nhds B S s),
      meromorphicOrderAt_mul (A.complexL_mero ..) (B.complexL_mero ..),ordL_eq,ordL_eq,
      WithTop.coe_add])

lemma isMultiplicative_leadL :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.leadL S s) where
  base := by rw [leadL, complexL_null]; exact meromorphicTrailingCoeffAt_const
  congr e := by rw [leadL,leadL,complex_congr _ _ S e]
  prod A B := (meromorphicTrailingCoeffAt_congr_nhdsNE (A.complexL_prod_nhds B S s)).trans
    ((A.complexL_mero S s).meromorphicTrailingCoeffAt_mul (B.complexL_mero S s))

lemma ordL_ind (V : Artin qbar (GK L)) (e : K ≤ L) :
    (V.ind e).ordL S s = V.ordL (overPlaces (inc e) S) s := by
  rw [ordL,ordL,complex_ind]

lemma leadL_ind (V : Artin qbar (GK L)) (e : K ≤ L) :
    (V.ind e).leadL S s = V.leadL (overPlaces (inc e) S) s := by
  rw [leadL,leadL,complex_ind]

end Artin

end OAI.NumberTheory.Transcendence
