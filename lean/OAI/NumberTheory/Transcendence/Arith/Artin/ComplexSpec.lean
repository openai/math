module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Complex
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.Relative

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith CFT NumberField
open scoped Classical

namespace Artin

section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A : Artin qbar (GK K)) (S : Finset (FinPlace K)) [ComplexTheory]

theorem complexL_spec (L) : A.IsComplexL S L ↔ L = A.complexL S :=
  (ComplexTheory.atField _).spec ..

theorem isComplexL : A.IsComplexL S (A.complexL S) :=
  (A.complexL_spec ..).mpr rfl

theorem complexL_meromorphicNFOn : MeromorphicNFOn (A.complexL S) Set.univ :=
  (A.isComplexL S).nf

theorem complexL_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (A.eulerDen v s)⁻¹) (A.complexL S s) :=
  (A.isComplexL S).euler _ hs

theorem complexL_ne_zero {s : ℂ} (hs : 1 < s.re) : A.complexL S s ≠ 0 :=
  (ComplexTheory.atField _).ne _ _ _ hs

theorem eulerDen_ne_zero (v : FinPlace K) {s : ℂ} (hs : s.re ≠ 0) :
    A.eulerDen v s ≠ 0 :=
  (ComplexTheory.atField _).den_ne _ _ _ hs

end

structure ComplexMoreAt (K : IntermediateField ℚ ℂ) [NumberField K] : Prop where
  congr (A B : Artin qbar (GK K)) (S) :
    A.character = B.character → A.complexL S = B.complexL S
  ind {F : IntermediateField ℚ ℂ} [NumberField F] (h : F ≤ K) (A : Artin qbar (GK K)) (S) :
    (A.ind h).complexL S = A.complexL (overPlaces (inc h) S)
  char {χ : GalChar K} {ψ : Hecke K} (S) :
    Match χ ψ → χ.toArtin.complexL S = ψ.L S
  eulerDen_char (χ : GalChar K) (v) (s) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)
  rank_char (χ : GalChar K) (v) :
    χ.toArtin.localRank v = if χ.Split v then 1 else 0
  order [IsTotallyReal K] (A : Artin qbar (GK K)) (S) :
    A.IsOdd → meromorphicOrderAt (A.complexL S) 0 = ↑((∑ v ∈ S, A.localRank v : ℕ) : ℤ)

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

/-- If an induced character is a sum of characters then L(0) is a product;
also split-place counts sum correctly. -/
structure IndCharConsequences
    (h : K ≤ L) {ι : Type} [Fintype ι] (χ : ι → GalChar K) (θ : GalChar L) : Prop where
  card (S : Finset (FinPlace K)) :
    ∑ i, (S.filter (χ i).Split).card = ((overPlaces (inc h) S).filter θ.Split).card
  prod_L (S : Finset (FinPlace K)) (ψ : ι → Hecke K) (φ : Hecke L) :
    (∀ i, Match (χ i) (ψ i)) → Match θ φ →
      ∏ i, (ψ i).L S 0 = φ.L (overPlaces (inc h) S) 0

class ComplexSpec : Prop extends ComplexTheory where
  more (K : IntermediateField ℚ ℂ) [NumberField K] : ComplexMoreAt K
  /-- Making a character identity. -/
  character_ind_sum
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) {ι : Type} [Fintype ι] (χ : ι → GalChar K) (θ : GalChar L) :
    (∀ i, (χ i).baseChange h = θ) →
    Function.Injective χ →
    (letI := incAlg h; Fintype.card ι = Module.finrank K L) →
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar)
  /-- Using a character identity. -/
  ind_summary
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    [IsTotallyReal K] [IsTotallyReal L]
    (h : K ≤ L) {ι : Type} [Fintype ι] (χ : ι → GalChar K) (θ : GalChar L) :
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar) →
    (∀ i, (χ i).IsOdd) → θ.IsOdd →
    IndCharConsequences h χ θ

lemma ComplexTheory.assemblyStep [ComplexSpec] : ComplexTheory := inferInstance

variable [ComplexSpec] (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

theorem complexL_congr (h : A.character = B.character) : A.complexL S = B.complexL S :=
  (ComplexSpec.more _).congr _ _ _ h

theorem complexL_ind (h : L ≤ K) (T : Finset (FinPlace L)) :
    (A.ind h).complexL T = A.complexL (overPlaces (inc h) T) :=
  (ComplexSpec.more _).ind ..

theorem IsOdd.order_complexL [IsTotallyReal K] {V : Artin qbar (GK K)} (h : V.IsOdd) :
    meromorphicOrderAt (V.complexL S) 0 = ↑((∑ v ∈ S, V.localRank v : ℕ) : ℤ) :=
  (ComplexSpec.more _).order _ _ h

theorem IsOdd.complexL_empty_zero_ne [IsTotallyReal K] {V : Artin qbar (GK K)} (h : V.IsOdd) :
    V.complexL ∅ 0 ≠ 0 := by
  apply (V.complexL_meromorphicNFOn ∅ (Set.mem_univ 0)).meromorphicOrderAt_eq_zero_iff.mp
  simp [h.order_complexL]

end Artin

namespace Arith.CFT

variable [Artin.ComplexSpec] {K : IntermediateField ℚ ℂ} [NumberField K]

theorem Match.complexL {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ)
    (S : Finset (FinPlace K)) : χ.toArtin.complexL S = ψ.L S :=
  (Artin.ComplexSpec.more _).char _ h

namespace Char

variable (χ : GalChar K)

theorem eulerDen_toArtin (v : FinPlace K) (s : ℂ) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) :=
  (Artin.ComplexSpec.more _).eulerDen_char ..

theorem localRank_toArtin (v : FinPlace K) :
    χ.toArtin.localRank v = if χ.Split v then 1 else 0 :=
  (Artin.ComplexSpec.more _).rank_char ..

theorem r_toArtin (p : ℕ) :
    χ.toArtin.r p = ((pPlaces K p).filter χ.Split).card := by
  simp only [Artin.r, localRank_toArtin, Finset.sum_boole, Nat.cast_id]

end Char

end Arith.CFT

end OAI.NumberTheory.Transcendence
