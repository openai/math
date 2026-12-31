module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Breakdown
import OAI.NumberTheory.Langlands.RowsNormalize
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Recovering coefficients by linear projection

Instead of choosing an invertible system, apply a (discontinuous)
projection to algebraic numbers to equations on a dense set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

/-- Inputs additionally used for reversing detection. -/
class Recovery [PeriodRings] : Prop where
  arithmetic {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) :
    X.Simple → X.Geometric → HeightCondition X.aFrobTrace (degreeOne F)
  dense {F : Type} [Field F] [NumberField F] (s : Set (FinPlace F)) :
    s ∈ primeDensityPlaces F →
    Dense {g | ∃ v ∈ s, ∃ x, g = x * v.aFrob * x⁻¹}
  combine {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] (f : I → FinPlace F → QpBar p) (w : I → QpBar p) :
    (∀ i, HeightCondition (f i) (degreeOne F)) →
    (∀ i, IsAlgebraic ℚ (w i)) →
    HeightCondition (fun v => ∑ i, w i * f i v) (degreeOne F)

variable {I : Type} [Fintype I] {c : Chorus (QpBar p) (AbsGal F) I}

private theorem projection (D : Type) [Field D] [CharZero D] :
    ∃ P : D →+ D, (∀ z, IsAlgebraic ℚ z → P z = z) ∧
      (∀ z, IsAlgebraic ℚ (P z)) ∧
      ∀ x y, IsAlgebraic ℚ y → P (x*y) = P x * y := by
  let E := algebraicClosure ℚ D
  let i := Algebra.linearMap E D
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E D).injective)
  let P := i.comp g
  refine ⟨P.toAddMonoidHom,?_,fun z => mem_algebraicClosure_iff.mp (g z).property,?_⟩
  · intro z hz
    let w : E := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
    exact congrArg i (LinearMap.congr_fun hg w)
  · intro x y hy
    let w : E := ⟨y,mem_algebraicClosure_iff.mpr hy⟩
    rw [mul_comm x,mul_comm _ y]
    exact P.map_smul w x

lemma eventually_alg {f : FinPlace F → QpBar p} {l} (h : HeightCondition f l) :
    ∀ᶠ v in l, IsAlgebraic ℚ (f v) := by
  obtain ⟨E,he,_,e⟩ := h
  have := Algebra.IsAlgebraic.of_finite ℚ E
  filter_upwards [e] with v hv
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨f v,hv.1⟩ : E)).algHom E.val

variable [PeriodRings] [Recovery]

private lemma see_zero (cont : ∀ i, (c.V i).IsContinuous)
    (h : ∀ᶠ v in primeDensityPlaces F, c.char v.aFrob = 0) :
    c.char = 0 := by
  have closed : IsClosed {g | c.char g = 0} :=
    isClosed_eq (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (cont i).continuous_char) continuous_const
  funext g
  apply closed.closure_subset
  apply closure_mono _ (Recovery.dense {v | c.char v.aFrob = 0} h g)
  rintro _ ⟨v,hv,x,rfl⟩
  change c.char _ = 0
  simp only [Chorus.char,FRep.char_conj]
  exact hv

lemma recover (hc : Clear c) (geom : ∀ i, (c.V i).Geometric)
    (height : HeightCondition (listen c).f ((listen c).test primeDensity))
    (i : I) : IsAlgebraic ℚ (c.a i) := by
  have ar j := Recovery.arithmetic _ (hc.simple j) (geom j)
  obtain ⟨P,fix,alg,mul⟩ := projection (QpBar p)
  let d := { c with a := fun j => c.a j - P (c.a j) }
  have full := Chorus.full_of_simple hc.simple hc.distinct hc.ne
  suffices d.char = 0 by
    have e := Chorus.coeff_eq_zero_of_char_eq_zero (c:=d) full.density full.dim_pos this i
    exact (sub_eq_zero.mp e).symm ▸ alg (c.a i)
  apply see_zero (c:=d) hc.cont
  have tr : ∀ᶠ v in degreeOne F, ∀ j, IsAlgebraic ℚ ((c.V j).char v.aFrob) :=
    eventually_all.mpr fun j => eventually_alg (ar j)
  rw [listen,Track.all_density] at height
  filter_upwards [primeDensityPlaces_le_degreeOne tr,eventually_alg height] with v hv w
  simp only [d,Chorus.char,sub_mul,Finset.sum_sub_distrib,sub_eq_zero,
    ← fun j => mul (c.a j) _ (hv j),← map_sum]
  exact (fix _ w).symm

lemma chorus_height (hc : Clear c) (geom : ∀ i, (c.V i).Geometric)
    (alg : ∀ i, IsAlgebraic ℚ (c.a i)) :
    HeightCondition (listen c).f ((listen c).test cofinite) := by
  rw [Track.test_cofinite]
  exact Recovery.combine _ _ (fun i => Recovery.arithmetic _ (hc.simple i) (geom i)) alg

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
