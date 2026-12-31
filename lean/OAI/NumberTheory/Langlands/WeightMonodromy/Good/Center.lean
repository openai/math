module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.Exterior
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.TraceInduction
import OAI.NumberTheory.Langlands.FRep.WeightTate
import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# The determinant argument

Assume only that simple effective geometric representations have
nonnegative integral good weights. Then on any nonzero geometric
representation, any good weight is the arithmetic weight. Compare
Lemma Z:det; use the induction formulas rather than a splitting prime.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Good

open FRep

variable [PeriodRings]

/-- Hypothesis in Z:det. -/
@[expose] public def EffectiveWeight : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → X.Simple → X.Effective →
      ∃ w : ℕ, X.GoodWeight w

variable [GeoAPI] (h : EffectiveWeight)
    {p : ℕ} [Fact p.Prime] {w : ℤ}
include h

private theorem zero {B : FRep (QpBar p) (AbsGal ℚ)}
    (hg : B.Geometric) (hd : B.dim = 1) (ht : ∀ τ, B.ht τ = {0}) (hw : B.GoodWeight w) :
    w = 0 := by
  have hdd : B.dual.dim = 1 := by simpa
  obtain ⟨n,hn⟩ := h hg (simple_of_dim_one hd) (by simp [Effective,ht])
  obtain ⟨m,hm⟩ := h hg.dual (simple_of_dim_one hdd) (by simp [Effective,hg.ht_dual,ht])
  have e := hw.unique hn (by omega)
  have e' := hw.dual.unique hm (by omega)
  omega

private theorem rat {Y : FRep (QpBar p) (AbsGal ℚ)}
    (hg : Y.Geometric) (hd : 0 < Y.dim) (hw : Y.GoodWeight w) :
    Y.arithWeight = w := by
  let σ := algebraMap ℚ (QpBar p)
  let a := (Y.ht σ).sum
  have ht τ : ((line Y.det).tate (-a)).ht τ = {0} := by
    rw [hg.det.ht_tate,hg.ht_det,Subsingleton.elim τ σ]
    simp [a]
  have e : 2 * a = w * Y.dim := by
    have := zero h (hg.det.tate _) (by simp) ht (hw.det.tate _)
    linarith
  rw [arithWeight, Finset.sum_eq_single σ, Module.finrank_self, Nat.cast_one, one_mul]
  · rw [div_eq_iff (by positivity)]
    exact_mod_cast e
  · exact fun _ _ h => False.elim (h (Subsingleton.elim ..))
  · simp

public theorem center [IndGeomAPI] [IndFrobAPI]
    {F : Type} [Field F] [NumberField F] {X : FRep (QpBar p) (AbsGal F)}
    (hg : X.Geometric) (hd : 0 < X.dim) (hw : X.GoodWeight w) :
    X.arithWeight = w := by
  let f := ClosureHom.of (algebraMap ℚ F)
  rw [← hg.arithWeight_galInd f]
  refine rat h (hg.galInd f) ?_ (hw.galInd hg.finitelyRamified f)
  rw [dim_galInd _ _ f.finite]
  rw [← f.index_range f.finite]
  exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hd

end OAI.NumberTheory.Langlands.WeightMonodromy.Good
