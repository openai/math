module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Varieties.Travel
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.ResAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Varieties.Deform
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.PlacesCenter
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WD.Grade
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Weight–monodromy transfer from number fields

The global case of `cor:varieties` via Theorem A, using the
`GeoWeightPurity` characterization of constituent weights. Plus
restriction to an arbitrary local field over the number field.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.CohomWeight

open WeilDegree AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {F : Type} [Field F] [NumberField F]
  {l : ℕ} [Fact l.Prime] {i : ℕ}

lemma iso {D E : WD (QpBar l) (LocalWeil K)}
    (h : CohomWeight i D) (e : D.Iso E) : CohomWeight i E := by
  intro g hg j x hx
  rw [← (e.gr j).roots] at hx
  exact h g hg j x hx

lemma restrict {D : WD (QpBar l) (LocalWeil K)}
    (h : CohomWeight i D) {f : LocalWeil L →* LocalWeil K} (hf : Compatible f) :
    CohomWeight i (D.comp f hf) := by
  intro g hg j x hx
  obtain ⟨hw, ha, hb⟩ := h (f g) ((hf.deg_pos g).mpr hg) j x hx
  have hq : resCard L = resCard K ^ hf.d := hf.q_eq
  refine ⟨?_,ha,?_⟩
  · rw [hq, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
    rw [hf.deg_eq, Int.cast_mul, Int.cast_natCast] at hw
    ring_nf at hw ⊢
    exact hw
  · rw [hf.deg_eq, mul_assoc, zpow_mul, zpow_natCast] at hb
    rwa [hq, Nat.cast_pow]

variable [PeriodRings] [LocalWDData]

lemma localize [LocalWDTheory] [GeoAPI]
    {X : FRep (QpBar l) (AbsGal F)} (hX : X.Geometric)
    (hw : ∀ v : FinPlace F, CohomWeight i (X.wd v))
    {Y : FRep (QpBar l) (AbsGal K)} (hY : Y.LocalGeometric)
    (f : F →+* K) (h : ∀ r : ClosureHom F K, r.base = f → (X.galRes r).Iso Y) :
    CohomWeight i Y.localWD := by
  obtain ⟨v, _, hf⟩ := FinPlace.exists_of_hom f _ (norm_resChar K)
  let r : ClosureHom v.Comp K := ClosureHom.of (v.toPlace.extend f hf)
  have hr : Isometry r.base := v.toPlace.isometry_extend f hf
  have e : ((X.loc v).galRes r).Iso Y := by
    rw [FRep.loc, FRep.galRes_galRes]
    exact h _ (RingHom.ext (v.toPlace.extend_algebraMap f hf))
  have hv := hX.loc v
  have hrX := (FRep.localGeometric_galRes_iff r hr).mpr hv
  exact ((hw v).restrict (LocalWeil.compatible_map r hr.continuous)).iso
    ((hv.localWD_galRes r hr).symm.trans (hrX.localWD_iso hY e))

variable [GlobalWeightMonodromy] [GeoWeightPurity]

lemma of_weight {X : FRep (QpBar l) (AbsGal F)}
    (hX : X.Geometric) (ht : X.HTRange (-(i : ℤ)) 0)
    {ι : QpBar l ≃+* ℂ} (hw : X.HasWeight ι i)
    (v : FinPlace F) : CohomWeight i (X.wd v) := by
  have w := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace hX v
  have h : PureAt X v (-(i : ℝ)) := w.common (fun Y hs hy => by
    rw [(hX.hasWeight_iff ι i).mp hw Y hs hy]
    simp)
  intro g hg j x hx
  rw [v.resCard_comp]
  obtain ⟨hb, ha⟩ := w.integral_graded ht g hg j x hx
  refine ⟨?_, by simpa using ha, by simpa using hb⟩
  rw [show (-(deg g : ℝ)) * ((i : ℝ) + j) = deg g * (-(i : ℝ) - j) by ring]
  exact h.graded g j x hx

variable [Cohomology] [FiniteDimensionality] [GlobalGeometric] [GlobalPure]

theorem of_number_field (X : Var F) (v : FinPlace F) :
    CohomWeight i ((X.rep l i).wd v) := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv l
  refine of_weight (GlobalGeometric.geometric X l i) (GlobalGeometric.htRange X l i)
    (ι := ι) ?_ v
  exact (GlobalPure.pure X l i).mono fun v hv z hz => by simpa using hv ι z hz

end OAI.NumberTheory.Langlands.WeightMonodromy.CohomWeight

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

open Analysis.Langlands ArithmeticGeometry.Langlands

set_option autoImplicit false

open AlgebraicGeometry.Langlands.EtaleTheory Var Filter

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma dense_algebraic : Dense {x : K | IsAlgebraic ℚ x} := by
  let p := (resChar K).val
  let := normedAlgebraOfIsometry _ (isometry_pClosure K p rfl)
  have := LocalFld.finiteDimensional ℚ_[p] K
  intro x
  refine mem_closure_algebraic K ℚ_[p] ?_ (Algebra.IsSeparable.isSeparable _ x)
  intro z
  refine closure_mono ?_ (mem_closure_image (continuous_algebraMap _ _).continuousAt
    (Padic.denseRange_ratCast p z))
  rintro _ ⟨_, ⟨q,rfl⟩,rfl⟩
  exact ⟨q, (map_ratCast _ _).symm⟩

variable [PeriodRings] [LocalWDData] [Cohomology] [FiniteDimensionality]
  [LocalWDTheory] [GeoAPI] [GlobalWeightMonodromy] [GeoWeightPurity]
  [GeometricBC] [GlobalGeometric] [GlobalPure] [LocalGeometricity]

theorem all [DiscLaw] : WeightForVarieties where
  weight {K} _ _ _ X l _ i := by
    refine ⟨LocalGeometricity.geo X l i, ?_⟩
    obtain ⟨R,Y,b,A,_,_,_,e,T,he,hT,travel⟩ := DiscLaw.descend X l i
    have ft : Algebra.FiniteType ℤ R := R.alg.fg_iff_finiteType.mp R.property
    refine @algebraicize K R _ ft _ _ A _ _ _ dense_algebraic e he T hT
      (fun x : R →+* K => ∀ Z, Y.BaseOver x Z → CohomWeight i (Z.rep l i).localWD)
      ?_ ?_ _ _ b
    · intro F _ _ u f Z c
      refine CohomWeight.localize (GlobalGeometric.geometric (Y.change f) l i)
        (CohomWeight.of_number_field _) (LocalGeometricity.geo _ _ _) u ?_
      rintro r rfl
      obtain ⟨d,_⟩ := (Y.changeOver f).factor c rfl
      exact d.res l i
    · intro g
      refine (travel g).mono fun t iso w Z c => ?_
      let d := Y.changeOver ((e t).toRingHom.comp g)
      exact (w _ d).iso (iso _ _ c d).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties
