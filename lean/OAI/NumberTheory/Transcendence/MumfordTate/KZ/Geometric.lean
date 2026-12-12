module

import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GeometricPlusDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Ready
public import OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionDefs
import OAI.NumberTheory.Transcendence.MumfordTate.G.Lift
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cochar
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeStatement
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.Groups.RSys.Entry
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Splitting
import OAI.NumberTheory.Transcendence.Groups.Group.Equations

/-!
# KZ periods on geometric systems

Apply the archimedean degree bound and field/ring identification
to inverse torsors for geometric systems.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ
open MumfordTate Groups Degree Matrix

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

def Y (X : Sys K n) (P : GL n ℂ) : HSys n where
  T t := X.T (.hod t)
  P := P

lemma mt (X : Sys K n) (P : GL n ℂ) : X.mt RI.hod = (Y X P).mt id :=
  le_antisymm
    (X.mt_minimal _ ((Y X P).zClosed_mt id) ((Y X P).definedOver_mt id)
      ((Y X P).T_mem_mt id))
    ((Y X P).mt_minimal _ (X.zClosed_mt RI.hod) (X.definedOver_mt RI.hod) (X.T_mem_mt RI.hod))

lemma torsor (Z : HSys n) (hc : Z.HComparison) (h : GL n ℂ) :
    h ∈ T Z.P ↔ h * Z.P ∈ Z.mt id := by
  have e : h ∈ T Z.P ↔ h⁻¹ ∈ zClosureOver qbar {Z.P} := by
    rw [mem_zClosureOver_iff_GLRelations]
    simp [mem_GLRelations, T, ev]
  rw [e, hc.generic, ← hc.group_eq]
  change Z.P⁻¹ * h⁻¹ ∈ Z.group ↔ _
  rw [← _root_.mul_inv_rev, inv_mem_iff]

lemma read_eq_one (Z : HSys n) (p : Poly n) : read Z 1 p = ev p Z.P⁻¹ := by
  rw [Degree.read, one_mul, ev]

lemma ev_mem [Rings] {Z : HSys n} (hZ : HGeometric Z) (p : Poly n) :
    ev p Z.P⁻¹ ∈ localized := by
  rw [ev]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact localized.algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp ?_
    change _ ∈ (localized : Set ℂ)
    rw [← Rings.arch le_rfl]
    rcases i with ⟨(_|_), i, j⟩
    · exact RSys.Pred.inv_mem_periodRing hZ i j
    · rw [glEntries, inv_inv]
      exact RSys.Pred.mem_periodRing hZ i j

lemma onT [Rings] [Fields] [HComparisonTheorem] (d : DegreeBound)
    (c : CocharacterClass) {X : Sys K n} {P} (hZ : HGeometric (Y X P)) : OnT X P := by
  let Z := Y X P
  have hc := HGeometric.hComparison hZ
  have e (h) : h ∈ T P ↔ h * P ∈ X.mt RI.hod := by rw [mt X P]; exact torsor Z hc h
  refine ⟨Set.ext e, fun p q => ?_, ev_mem (Z := Z) hZ, fun i j => ?_, ?_⟩
  · refine ⟨fun h y hy => ?_, fun h => h _ ((e _).mpr (by rw [inv_mul_cancel]; exact one_mem _))⟩
    have : read Z 1 p = read Z 1 q := by rw [read_eq_one, read_eq_one]; exact h
    have h' := Degree.Result.generic d (X := Z) hZ p q this _ ((torsor Z hc y).mp hy)
    rw [Degree.read, mul_inv_cancel_right] at h'
    exact h'
  · change _ ∈ (periodField : Set ℂ)
    rw [← Fields.arch le_rfl]
    exact RSys.Pred.mem_periodField hZ i j
  · intro p k hp μ hμ hs σ g h hg hh
    constructor
    · intro t
      rw [e, mul_assoc]
      exact mul_mem (mul_mem hg (X.definedOver_mt RI.hod σ (.rat σ) (hμ _))) ((e _).mp hh)
    · rw [mt X P] at hμ hg
      have hb := (Degree.Result.bound d (X := Z) hZ p k (by rw [read_eq_one]; exact hp)).splitting
        c hc.mhs hμ hs hg ((torsor Z hc h).mp hh) σ
      simp only [Degree.read, ← mul_assoc, mul_inv_cancel_right] at hb
      exact hb

lemma y_mul {X : Sys K n} (hX : HGeometric (Y X X.P)) (A : GL n ℂ)
    (hA : ∀ i j, A i j ∈ qbar) : HGeometric (Y X (A * X.P)) := by
  let Z := Y X X.P
  have : Y X (A * X.P) = Z.changeFrames 1 A := by
    refine RSys.ext ?_ (funext fun t => ?_)
    · rw [RSys.changeFrames_P, inv_one, mul_one]; rfl
    · rw [RSys.changeFrames_T, inv_one, mul_one, one_mul]; rfl
  rw [this]
  refine (archRule qbar).closed.subquotient hX (.of_epi
    (RSys.isHom_changeFrames isRationalPoint_one ?_)
    (glLinear _).surjective)
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff]
  exact fun i j => isRationalPoint_iff.mpr ⟨⟨_, hA _ _⟩, rfl⟩

public theorem GeometricResult.assemblyStep [Fields] [Rings] [HComparisonTheorem]
    (d : DegreeBound) (c : CocharacterClass) : GeometricResult where
  field := Fields.geo
  onT pp K _ n _ _ X hX :=
    KZ.onT d c (GeometricAt.arch hX (nf_le_qbar _))
  afterChange pp K _ n _ _ X hX A hA :=
    KZ.onT d c (y_mul (GeometricAt.arch hX (nf_le_qbar _)) A hA)
  realized pp K _ z hz := by
    change z ∈ (localized : Set ℂ) at hz
    rw [← Rings.sys pp (nf_le_qbar K)] at hz
    obtain ⟨n, X, hX, i, j, rfl⟩ := (sysRule pp K).closed.entry hz
    refine ⟨n, X, hX, ⟨MvPolynomial.X (true, i, j), ?_⟩, i, j, rfl⟩
    rw [ev, MvPolynomial.aeval_X, glEntries, inv_inv]
  span n := by
    have h (x) (hx : IsRealPeriodIn n x) : (x : ℂ) ∈ integralSpan n :=
      Submodule.subset_span ⟨x, ⟨n, le_rfl, hx⟩, rfl⟩
    refine ⟨h, fun z hr hi => ?_, ?_, le_sup_left⟩
    · rw [← z.re_add_im, mul_comm]
      have i : Complex.I ∈ qbar :=
        IsIntegral.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isIntegral_one.neg)
      exact add_mem (h _ hr) ((integralSpan n).smul_mem ⟨_, i⟩ (h _ hi))
    · change integralSpan n ≤ periodRing.toSubmodule
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, ⟨m, -, hx⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨x, ⟨m, hx⟩, rfl⟩

lemma range_eq (P : GL n ℂ) :
    (MvPolynomial.aeval (glEntries P) : Poly n →ₐ[qbar] ℂ).range = matrixAlg qbar P := by
  rw [MvPolynomial.aeval_range]
  congr 1
  ext
  simp [glEntries]

lemma regular [Rings] [RSys.IntersectionTheory.{0}] [HComparisonTheorem]
    (Z : HSys n) (hZ : HGeometric Z) (p q : Poly n)
    (h : ev p Z.P⁻¹ / ev q Z.P⁻¹ ∈ localized) :
    ∃ r : Poly n, ev r Z.P⁻¹ = ev p Z.P⁻¹ / ev q Z.P⁻¹ := by
  have rg : Z.Principal.periodRing =
      (MvPolynomial.aeval (glEntries Z.P⁻¹) : Poly n →ₐ[qbar] ℂ).range := by
    rw [range_eq, matrixAlg_inv]
    apply le_antisymm
    · exact RSys.Pred.periodRing_le_iff.mpr fun _ _ _ _ h => RSys.GeneratedBy.matrixAlg_le h
    · exact RSys.Pred.matrixAlg_le_periodRing (RSys.GeneratedBy.refl Z)
  have v (p : Poly n) : ev p Z.P⁻¹ ∈ Z.Principal.periodField :=
    Z.Principal.periodRing_le_periodField (by rw [rg]; exact ⟨p, rfl⟩)
  have cl := (archRule qbar).closed
  have cat : RSys.Pred.GenericCategory HGeometric :=
    ⟨cl, fun _ _ _ _ hx => (HGeometric.hComparison hx).generic⟩
  have href : ev p Z.P⁻¹ / ev q Z.P⁻¹ ∈ Z.Principal.periodRing := by
    rw [← cat.hasIntersection.contract Z.tensorClosed_principal (cl.principal_le hZ)]
    refine ⟨?_, Z.Principal.periodField.div_mem (v p) (v q)⟩
    change _ ∈ (localized : Set ℂ) at h
    rwa [← Rings.arch le_rfl] at h
  rw [rg] at href
  exact href

public theorem DegreeCoverage.assemblyStep [Rings] [RSys.IntersectionTheory.{0}]
    [HComparisonTheorem] [G.ReadyComparison] (he : G.ReadyExists)
    (h : GeometricResult) : DegreeCoverage where
  regularity pp K _ n _ _ X hX P hP p q hq hpq := by
    have hZ₀ : HGeometric (Y X X.P) := GeometricAt.arch hX (nf_le_qbar _)
    obtain ⟨hZ, t⟩ : HGeometric (Y X P) ∧ OnT X P := by
      rcases hP with rfl | ⟨A, rfl, hA⟩
      · exact ⟨hZ₀, h.onT _ _ _ hX⟩
      · exact ⟨y_mul hZ₀ _ hA, h.afterChange _ _ _ hX _ hA⟩
    obtain ⟨r, hr⟩ := regular (Y X P) hZ p q hpq
    refine ⟨r, hr, ?_⟩
    simp only [ev, ← map_mul]
    apply (t.faithful _ _).mp
    simp only [ev, map_mul]
    rw [mul_comm]
    exact ((eq_div_iff hq).mp hr).symm
  representative K n _ _ X P ht p d hp μ hμ hs ν hν σ g h hg hh := by
    obtain ⟨a, ha, e⟩ := hν
    have ham := X.definedOver_mt RI.hod σ (.rat σ) ha
    have h' : (twist σ a)⁻¹ * h ∈ T P := by
      simp only [ht.torsor, Set.mem_ofPred_eq, mul_assoc] at hh ⊢
      exact mul_mem (inv_mem ham) hh
    simpa only [e, twist_mul, twist_inv, mul_assoc] using
      ht.degree p d hp μ hμ hs σ _ _ (mul_mem hg ham) h'
  arch Z hZ := by
    obtain ⟨pp, hpp⟩ := he
    have := G.ReadyComparison.comparing pp
    obtain ⟨K, hK, X, hX, rfl⟩ := HGeometric.lift pp hZ
    exact ⟨pp, K, hK, X, hX, rfl, mt X X.P, rfl⟩

public theorem SplittingCheck.assemblyStep [HodgeSumMHS] : SplittingCheck := by
  intro n _ _ K I X h hX μ hμ
  change _ ↔ ∀ i, X.F h i = weightFiltration μ i
  constructor
  · intro hs i
    refine (hs.weightFiltration_eq ?_ i).symm
    have e := HodgeSumMHS.exhausts hX
    let ν := e.hom.comp (MonoidHom.inl _ _)
    have hr : Regular ν := e.regular.comp (regular_id.prodMk regular_const)
    rw [funext (e.f_eq_weightFiltration (μ:=ν) (by intro; rfl))]
    exact finite_weight hr
  · intro he
    rw [funext he]
    exact gr_weight hμ

end OAI.NumberTheory.Transcendence.KZ
