module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GermAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.ShearOrder

/-!
# Shear connections between terminals

 Related: FullBand.Shear already has a
transport lemma for scalar shears. Same conjugation argument.
Compare also reindex logic in ExistenceOfSamples.tv_block. TransvectionStruct
already supports exactly such reindexing.
Compare Digit.Columns for block criterion in the finite-band regime.
See also HodgeBounds pluck single-shear factorizations in progress
(small overlap expected); here entirely macro order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable {Ω I J : Type} [Digit] [FullBand.Numeric] [StateSpace.ComplexFacts]
  {B : Batch Ω} [B.VanishingBatch] {t : Therm} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

abbrev link {I J : Type} [DecidableEq I] [DecidableEq J]
    {R : Type*} [Semiring R] (g : Matrix J I R) :
    Matrix (I ⊕ J) (I ⊕ J) R := fromBlocks 1 0 g 1

section
omit [Digit] [FullBand.Numeric] [StateSpace.ComplexFacts]
variable {R : Type*} [CommRing R]

lemma unit_link (g : Matrix J I R) : IsUnit (link g) :=
  isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,isUnit_one⟩

lemma link_add (g h : Matrix J I R) : link (g+h) = link g * link h := by
  simp [link,fromBlocks_multiply]

omit [Fintype I] [Fintype J] in
lemma link_single (j : J) (i : I) (z : R) :
    link (single j i z) = transvection (.inr j) (.inl i) z := by
  ext (_|_) (_|_) <;> simp [link,transvection,single_apply,one_apply]

end

def Connects (g : Matrix J I (UltraGerm B.U ℂ)) (x : ComplexBand B t I) (y : ComplexBand B t J) : Prop :=
  actByGerm (link g) (x.ctensor y) = x.ctensor y

namespace Connects

variable {g h : Matrix J I (UltraGerm B.U ℂ)} {x : ComplexBand B t I} {y : ComplexBand B t J}

lemma zero : Connects 0 x y := by simp [link,Connects]

lemma add (a : Connects g x y) (b : Connects h x y) : Connects (g + h) x y := by
  unfold Connects at *
  rw [link_add, jack_mul (unit_link _) (unit_link _), b, a]

lemma transport {p : Matrix I I (UltraGerm B.U ℂ)} {q : Matrix J J (UltraGerm B.U ℂ)}
    (hp : IsUnit p) (hq : IsUnit q) (eq : h * p = q * g) :
    Connects g x y ↔ Connects h (actByGerm p x) (actByGerm q y) := by
  have e : link h * fromBlocks p 0 0 q =
      fromBlocks p 0 0 q * link g := by
    simp [link,fromBlocks_multiply,eq]
  have v : IsUnit (fromBlocks p 0 0 q) := isUnit_fromBlocks_zero₁₂.mpr ⟨hp,hq⟩
  rw [Connects, Connects, ← jack_ctensor hp hq,← jack_mul (unit_link _) v, e, jack_mul v (unit_link _),
    (actByGerm _).injective.eq_iff]

lemma sum {S : Type*} {s : Finset S} {m : S → Matrix J I (UltraGerm B.U ℂ)}
    (h : ∀ i ∈ s, Connects (m i) x y) : Connects (∑ i ∈ s, m i) x y :=
  Finset.sum_induction m (fun g => Connects g x y) (fun _ _ => add) zero h

end Connects

variable [StateSpace.ActBlockLaw]

lemma connects_one {x y : ComplexBand B t I} : Connects 1 x y ↔ x ≤ y := by
  rw [← wire_blockLower_iff,← jack_flicker]
  · simp [blockLower,flicker_fromBlocks,matrixGerm_one,matrixGerm_zero,Connects,link]
  · exact isUnit_flicker.mpr (.of_forall fun _ => isUnit_blockLower ..)

lemma connects_iff {g : Matrix I I (UltraGerm B.U ℂ)} (hg : IsUnit g) {x y : ComplexBand B t I} :
    Connects g x y ↔ actByGerm g x ≤ y := by
  rw [Connects.transport (h := 1) hg isUnit_one (by simp), jack_one, connects_one]

variable [StateSpace.TensorFacts]

/-- Reduce to a two-wire shear, plus spectators. -/
private lemma tv_pair (x : I → ComplexBand B t Unit) (e : ((Unit ⊕ Unit) ⊕ J) ≃ I)
    (z : UltraGerm B.U ℂ)
    (h : z ≠ 0 → pin z (x (e (.inl (.inl ())))) ≤ x (e (.inl (.inr ())))) :
    actByGerm (Matrix.transvection (e (.inl (.inr ()))) (e (.inl (.inl ()))) z) (cfamily x) =
      cfamily x := by
  by_cases hz : z = 0
  · simp [hz]
  have ux := mat_smul_unit hz (I := Unit) isUnit_one
  have con := (connects_iff ux).mpr (h hz)
  let p := x (e (.inl (.inl ())))
  let q := x (e (.inl (.inr ())))
  let y := cfamily fun j => x (e (.inr j))
  let g := link (z • (1 : Matrix Unit Unit (UltraGerm B.U ℂ)))
  have ug : IsUnit g := unit_link _
  have view : cfamily x = ((p.ctensor q).ctensor y).creindex e := by
    calc
      _ = (cfamily (x ∘ e)).creindex e := by simp [creindex_cfamily,Function.comp_def]
      _ = _ := by rw [cfamily_sum,cfamily_sum,cfamily_unit,cfamily_unit]; rfl

  have eq : Matrix.transvection (e (.inl (.inr ()))) (e (.inl (.inl ()))) z =
      Matrix.reindex e e (fromBlocks g 0 0 1) := by
    let r : TransvectionStruct (Unit ⊕ Unit) (UltraGerm B.U ℂ) :=
      ⟨.inr (), .inl (), by simp, z⟩
    have he : r.toMatrix = g := by
      ext (_|_) (_|_) <;> simp [r,g,link,transvection,one_apply]
    change ((r.sumInl J).reindexEquiv e).toMatrix = _
    rw [TransvectionStruct.toMatrix_reindexEquiv,TransvectionStruct.toMatrix_sumInl,he]
    rfl
  change actByGerm g (p.ctensor q) = p.ctensor q at con
  rw [view,eq,jack_creindex (isUnit_fromBlocks_zero₁₂.mpr ⟨ug,isUnit_one⟩),jack_ctensor ug isUnit_one,
    jack_one,con]

lemma jack_tv_cfamily (x : I → ComplexBand B t Unit)
    {i j : I} (hne : i ≠ j) (z : UltraGerm B.U ℂ)
    (h : z ≠ 0 → pin z (x i) ≤ x j) :
    actByGerm (Matrix.transvection j i z) (cfamily x) = cfamily x := by
  classical
  let f := Sum.elim (fun _ : Unit => i) (fun _ : Unit => j)
  have inj : Function.Injective f := by
    rintro (_|_) (_|_) <;> simp [f, hne, hne.symm]
  let e := ((Equiv.ofInjective f inj).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  exact tv_pair x e z h

lemma connects_cfamily {x : I → ComplexBand B t Unit} {y : J → ComplexBand B t Unit}
    {g : Matrix J I (UltraGerm B.U ℂ)}
    (h : ∀ j i, g j i ≠ 0 → pin (g j i) (x i) ≤ y j) :
    Connects g (cfamily x) (cfamily y) := by
  rw [matrix_eq_sum_single g]
  refine .sum fun j _ => .sum fun i _ => ?_
  unfold Connects
  have f := jack_tv_cfamily (Sum.elim x y)
    (i := .inl i) (j := .inr j) (by simp) (g j i) (h j i)
  rw [cfamily_sum,← link_single] at f
  exact f

lemma jack_cfamily_le {x y : I → ComplexBand B t Unit} {g : Matrix I I (UltraGerm B.U ℂ)}
    (hg : IsUnit g)
    (h : ∀ j i, g j i ≠ 0 → pin (g j i) (x i) ≤ y j) :
    actByGerm g (cfamily x) ≤ cfamily y :=
  (connects_iff hg).mp (connects_cfamily h)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
