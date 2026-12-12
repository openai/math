module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlatness
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.HodgeFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvatureProof
import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionDescent
import OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredConnections
import OAI.NumberTheory.Transcendence.Groups.Hodge.BifiltrationGauge

-- Reuse local curvature vanishing for iterated periods (internal analytic lemma).

/-!
# Algebraic integrability and transversality

* Flatness by the analytic curvature lemma for iterated periods in portal coordinates
  and Hall detection, including the bracket after arbitrary pullback.
* Griffiths in de Rham coordinates and its algebraic formulation,
  by testing on plots.

Uses/adapts those imports and related prior work including on
projectors, e.g., see the analytic transversality argument for iterated periods (algebraic transversality
implies the disk test), the arguments for period systems.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence.IteratedPeriods
open GeometricPeriods (Tin)

-- Guard against defeq hazards.
set_option maxHeartbeats 30000

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n}

section Flat

open OAI.NumberTheory.Transcendence.IteratedPeriods

private lemma curve [Tin]
    {C : H.Mark → Matrix n n ℂ} {ω : Matrix n n Ω[H.A⁄ℚ]}
    (fit : IsHorizontalOnDisks H.absPoint C ω) (cont : Continuous C) (unit : ∀ s, IsUnit (C s)) :
    ZeroCurvature ℚ H.A ω := by
  -- As in GeometricPeriods.GermGeometry.FlagTests.
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ H.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ H.E := .mk
  have : Algebra.Smooth ℚ H.A := .comp ℚ H.E H.A
  -- As in IsHorizontalOnDisks.zeroCurvature, using portals/detection for halls.
  refine ⟨fun _ _ => Curves.exists_omegaExpr _, fun i j l hl => ?_⟩
  apply Curves.Conn.tensor_zero_test
  intro f f'
  refine Hall.eval_ext fun s => ?_
  rw [map_zero]
  obtain ⟨_,t,g,h,e⟩ := exists_portal s
  set x := view t s
  change g x = s at e
  have p : IsAnalyticCoordinateParametrization H.absPoint g x := h.glass.eventually.mono fun _ hg => ⟨hg.cont,hg.hol⟩
  have sur (a : Ω[H.A⁄ℚ] →ₗ[H.A] H.A) : ∃ u, ∀ b,
      (p.lineDisk u).contractDifferential b = H.absPoint (g x) (a b) := by
    let w : Tang (g x) := (H.eval (g x)).toSemilinearMap.comp a
    obtain ⟨u,hu⟩ := (h.bijective_tangentAt rfl).2 w
    refine ⟨u,fun b => ?_⟩
    change (h.glass.slice u).hit b = w b
    rw [← hu, Glass.tangentAt_apply]
  obtain ⟨u,hu⟩ := sur f
  obtain ⟨v,hv⟩ := sur f'
  rw [← e]
  exact fit.curvature_at_point_eq_zero cont unit p f f' u v hu hv i j l hl

public theorem TensorFlatnessLaws.of_prerequisites [Tin] : TensorFlatnessLaws where
  flat c f := curve (Panel.fits_iff_portrait.mp f)
    (Units.continuous_val.comp c.inv) (fun _ => Units.isUnit _)

private lemma mc [TensorFlatnessLaws] (h : X.Sound)
    {R : Type} [CommRing R] [Algebra ℚ R]
    (x : H.A →+* R) (d e : Derivation ℚ R R) :
    X.matrix x ⁅d, e⁆ =
      (X.matrix x e).map d - (X.matrix x d).map e +
        X.matrix x d * X.matrix x e - X.matrix x e * X.matrix x d := by
  let := x.toAlgebra
  have cur := TensorFlatnessLaws.flat h.cont h.conn
  ext i j
  have eq (δ : Derivation ℚ R R) :
      pullbackConnection X.conn δ (Pi.single j 1) = (X.matrix x δ).col j := by
    change δ ∘ _ + X.matrix x δ *ᵥ _ = _
    rw [mulVec_single_one]
    have : δ ∘ Pi.single j (1 : R) = 0 := by
      ext k
      simp [Pi.single_apply, apply_ite δ]
    rw [this,zero_add]
  have l := cur.pullbackConnection_lie d e (Pi.single j 1)
  simp only [eq] at l
  rw [add_sub_assoc, sub_add_sub_comm]
  exact congrFun l i

end Flat

section Grift

variable {i : ℤ} {f g : Matrix n n H.A}

-- Along a plot transport the j-th column of a projector.
private lemma column (h : X.Sound) (hf : X.Projector i f)
    (γ : Plot H) (j : n) :
    (X.P (γ.pt 0)).val *ᵥ (γ.hit ∘ connectionOnSections X.conn (f.col j)) ∈
      (X.fiber (γ.pt 0)).F (i-1) := by
  let C (s) := (X.P (γ.pt s)).val
  let B (s) := f.map (H.eval (γ.pt s))
  apply h.griff γ i (fun s => (C s * B s).col j)
  · let C' := C 0 * X.conn.map γ.hit
    let B' := f.map ((γ.hit) ∘ D ℚ H.A)
    have vel :
        C 0 *ᵥ (γ.hit ∘ connectionOnSections X.conn (f.col j)) =
          (C' * B 0 + C 0 * B').col j := by
      have t : γ.hit ∘ connectionOnSections X.conn (f.col j) =
          (X.conn.map γ.hit * B 0 + B').col j := by
        ext k
        simp [connectionOnSections, LinearMap.map_smulₛₗ, Matrix.mul_apply, mul_comm, add_comm, B, B']
      rw [t, show C' = _ from rfl, Matrix.mul_assoc, ← Matrix.mul_add]
      rfl
    rw [vel]
    have b : HasMatrixDerivAtZero B B' := fun _ _ => γ.der _
    exact hasDerivAt_pi.mpr fun k => (h.conn.jet γ).mul b k j
  · refine Filter.Eventually.of_forall fun s => ?_
    rw [hf.flag]
    exact ⟨Pi.single j 1,mulVec_single_one ..⟩

private lemma col_fix (h : X.Sound) (hf : X.Projector i f)
    (hg : X.Projector (i - 1) g) (γ : Plot H) (j : n) :
    let v := γ.hit ∘ connectionOnSections X.conn (f.col j)
    g.map (H.eval (γ.pt 0)) *ᵥ v = v := by
  intro v
  set s := γ.pt 0
  have hv : v ∈ (g.map (H.eval s)).mulVecLin.range := by
    have z := column h hf γ j
    rw [← hg.via] at z
    obtain ⟨w,hw,e⟩ := z
    have we : w = v := mulVec_injective_of_isUnit (X.P s).isUnit e
    exact we ▸ hw
  obtain ⟨w,e⟩ := hv
  rw [← e, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, hg.idem.eq]

private lemma transv [Tin]
    (h : X.Sound) (F : ℤ → Matrix n n H.A) (hF : ∀ i, X.Projector i (F i)) :
    IsGriffithsTransverse ℚ H.A X.conn F := by
  apply isGriffithsTransverse_of_columns
  · intro i
    exact (FilteredBounds.le_iff (hF _).idem _).mp
      ((hF _).sub (hF _) (sub_le_self i zero_le_one) (.id _))
  · intro r i j
    refine sub_eq_zero.mp (Plot.detect fun γ => ?_)
    rw [map_sub, sub_eq_zero]
    simp only [map_sum, LinearMap.map_smulₛₗ, smul_eq_mul]
    exact congrFun (col_fix h (hF r) (hF _) γ j) i

public theorem FormTransversality.of_prerequisites [Tin] : FormTransversality where
  hasTransverseForms h F hF R _ _ x i v hv := by
    let := x.toAlgebra
    exact transv h F hF R i v hv

end Grift

public theorem FilteredConnections.of_prerequisites [TensorFlatnessLaws] [FormTransversality] : FilteredConnections where
  lit {p _ H n _ _ X} h := {
    flat := mc h
    griff {R} _ _ x d i v hv := by
      let F j := Classical.epsilon (X.Projector j)
      have hF j : X.Projector j (F j) := Classical.epsilon_spec (h.alg j)
      have fix : (F i).map x *ᵥ v = v := by
        obtain ⟨w,e⟩ := hv
        change (F i).map x *ᵥ w = v at e
        rw [← e,mulVec_mulVec,← Matrix.map_mul,(hF _).idem.eq]
      let u := fun j => D ℚ R (v j) + ∑ k, v k • forms x (X.conn j k)
      refine ⟨d.liftKaehlerDifferential ∘ u, funext fun j => ?_⟩
      have a : ∑ k, x (F _ j k) • u k = u j :=
        FormTransversality.hasTransverseForms h F hF R x i v fix j
      replace a := congrArg d.liftKaehlerDifferential a
      simp only [map_sum,map_smul,smul_eq_mul] at a
      refine a.trans ?_
      simp only [u,map_add,map_sum,map_smul,smul_eq_mul,
        Derivation.liftKaehlerDifferential_comp_D]
      simp_rw [mul_comm (v _)]
      rfl
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
