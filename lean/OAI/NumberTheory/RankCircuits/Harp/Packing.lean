module

public import OAI.NumberTheory.RankCircuits.Spectral.Circuit
public import OAI.NumberTheory.RankCircuits.Harp.Pool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous NSA Growth

variable {E : Env} {I A B : Obj.{0}}

@[internal] def rawGram (a : QPack E I A) (b : Tile) (i j : I) : ℝˢ :=
  ★(Spectral.mass a b i j)

theorem rawGram_eq [f : HFinite A] (a : QPack E I A) (b i j) :
    rawGram a b i j =
      hsum (fun z => (Query.vec (a z) b i : ℝˢ) * Query.vec (a z) b j) := by
  standardize with f
  let := Fintype.ofFinite A
  rw [Spectral.mass,finsum_eq_sum_of_fintype]
  rfl

abbrev extraPages (I : Obj.{0}) :=
  UnionObj (fixed Bool) (I ×ᵢ I ×ᵢ fixed Spectral.Exterior.Ten) ×ᵢ fixed Bool

example {G : Scale} [G.Small I] : G.Small (extraPages I) := inferInstance

abbrev Counts (I : Obj.{0}) := I ⟶ᵢ ℕˢ

@[internal] def onPins {K : Obj.{0}} (a : I ⟶ᵢ K) : pins I ⟶ᵢ K :=
  opack fun p => a (ifst p)

@[simp] theorem onPins_apply {K : Obj.{0}} (a : I ⟶ᵢ K) (p) : onPins a p = a (ifst p) := by
  standardize; rfl

@[internal] def bufferCount (L : Counts I) : Counts I :=
  opack fun i => hcard I * (L i)^2 + 1

@[internal] def padding (L : Counts I) : Counts I :=
  opack fun i => 4 * hcard I * (L i)^2

@[scoped trop_trigger NSA.hnatCast] theorem bufferCount_cast (L : Counts I) (i) :
    (bufferCount L i : ℝˢ) = (hcard I : ℝˢ) * (L i : ℝˢ)^2 + 1 := by standardize; simp

@[scoped trop_trigger NSA.hnatCast] theorem padding_cast (L : Counts I) (i) :
    (padding L i : ℝˢ) = 4 * (hcard I : ℝˢ) * (L i : ℝˢ)^2 := by standardize; simp

namespace Pool

variable (P : Pool E I)

@[internal] def pairs (k : Counts I) : QPack E I (Reps (onPins k)) :=
  repeatBy (onPins k) P.pegs

@[internal] def flaw (v : Slant I) : Line E := ★[w := P.worldPool](w.flaw v)

@[simp] theorem pairs_apply (k) (p) : P.pairs k p = P.peg (Reps.index p) := by
  rw [pairs,repeatBy_apply,pegs_apply]

variable [fi : HFinite I]

theorem pays_flaw (L : Counts I) (v : Slant I)
    (small : ∀ b i, |(v b i : ℝˢ)|+1 ≤ L i) :
    Pays (oneBook (P.flaw v)) (P.lines (P.pairs (bufferCount L))) := by
  standardize with fi small
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact Spectral.Pool.pays_flaw _ L v (fun b i => by exact_mod_cast small b i)

theorem pack [fa : HFinite A] [fb : HFinite B] (L : Counts I)
    (a : QPack E I A) (d : QPack E I B)
    (gap : ∀ b i j, |rawGram d b i j - rawGram a b i j| ≤ (L i : ℝˢ) * L j)
    (small : ∀ b z i, |(Query.vec (d z) b i : ℝˢ)| ≤ L i) :
    Pays (P.lines a) (P.lines (UnionObj.elim d (P.pairs (bufferCount L)))) := by
  standardize with fi fa fb gap small
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card]
  refine Spectral.Pool.compare _ L a d (fun b i j => ?_) (fun b z i => by exact_mod_cast small b z i)
  specialize gap b i j
  rw [Spectral.mass_cast,Spectral.mass_cast] at gap
  exact_mod_cast gap

theorem circuit (L : Counts I) (u : Query E I)
    (small : ∀ b i, |(u.vec b i : ℝˢ)| ≤ L i) :
    ∃ a : QPack E I (extraPages I), (∃ z, a z = u) ∧
      (∀ z, Query.rate (a z) = u.rate) ∧
      (∀ z, Query.test (a z) = u.test ∨ Query.test (a z) = u.reverse.test) ∧
      Pays (P.lines a) (P.lines (P.pairs (padding L))) ∧
      (∀ b i j, rawGram a b i j = rawGram (P.pairs (padding L)) b i j) ∧
      (∀ z b i, (Query.vec (a z) b i : ℝˢ)^2 ≤ padding L i) := by
  standardize with fi small
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact Spectral.Pool.doubledCircuit _ L u (fun b i => by exact_mod_cast small b i)

end Pool
end OAI.NumberTheory.RankCircuits.Harp
