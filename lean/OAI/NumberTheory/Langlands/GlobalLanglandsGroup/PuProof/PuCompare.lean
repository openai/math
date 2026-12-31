module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.RS.WeakFE.WeakAPI
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuGeometry
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Comparison.Separate
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CompareFE
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.HilbDual.DetTwist
import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.UCusp.GlobalLoc

/-!
# The gamma law

Paper 6 pu:main. We apply `Comparison` to the discrepancy "auto gamma /
geom ratio" for a pair, with local character twist allowed. Off a finite
set of places we have exact Frobenius comparison. Even when twisting by
a **ramified** character there, we can control the discrepancy, as both
terms have empty divisors. Thus we can twist by general global characters
to make the summed comparison single out any local comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open Langlands Langlands.Extensions

open _root_.NumberField

open _root_.Filter Langlands.Param

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}

variable (F) in
public structure Standard : Prop where
  ne (v : FinPlace F) : stdCharacter v.Comp ≠ 1
  conductor : ∀ᶠ v : FinPlace F in cofinite, (stdCharacter v.Comp).conductor = 0

variable {n m : ℕ} (π : UCusp F n) (τ : UCusp F m)
  (X : URep.Class (ZF K ι))

open Classical in
def gamma (v : Place F) (χ : LocalChar v.Comp) : MerUnits :=
  if h : χ.IsUnitary then RS.pairGamma ((π.loc v).detTwist χ h) (τ.loc v)
  else 1

lemma gamma_one (v) :
    gamma π τ v 1 = RS.pairGamma (π.loc v) (τ.loc v) := by
  rw [gamma, dite_eq_left ContinuousMonoidHom.IsUnitary.one, HilbDual.detTwist_one]

lemma gamma_shift [NeZero n] [NeZero m] [FiniteRS.Theory] [HasNonarchAdmissibility]
    (hs : Standard F) (hz : ArchShift) (v) (z : ℂ) (h : z.re = 0) :
    gamma π τ v (.normPow _ z) = (gamma π τ v 1).translate z := by
  have hu : (LocalChar.normPow v.Comp z).IsUnitary := by
    intro x
    rw [LocalChar.norm_normPow]
    simp [h]
  rw [gamma_one, gamma, dite_eq_left hu]
  cases v with
  | finite v =>
    rw [RS.pairGamma_nonarch, RS.pairGamma_nonarch, HilbDual.toIrr_detTwist]
    exact FiniteRS.Factors.nu (hs.ne v) ..
  | infinite v =>
    rw [RS.pairGamma_arch, RS.pairGamma_arch]
    exact hz _ _ _ h hu

structure Good (v : FinPlace F) : Prop where
  p : (π.loc (.finite v)).Spherical
  t : (τ.loc (.finite v)).Spherical
  conductor : (stdCharacter v.Comp).conductor = 0
  unram : (X.toParam.comp (Prolong.std K ι v).locFin).Unramified
  roots : X.euler.roots v = (π.satake v).tensor (τ.satake v)

variable [FullLocalLaws K]

lemma often_good [NeZero n] [NeZero m] [HasFlath] [HasCoeff K]
    [PrimeDistribution K] (hw : WeakCorrTo K ι N) (hs : Standard F)
    (hn : n ≤ N) (hm : m ≤ N) :
    ∀ᶠ v in cofinite, Good π τ (coeff K ι π * coeff K ι τ) v := by
  filter_upwards [π.eventually_spherical, τ.eventually_spherical, hs.conductor,
    (coeff K ι π * coeff K ι τ).toParam.eventually_unramified_locFin,
    hw.satake hn π, hw.satake hm τ] with v hp ht hc hu hp' ht'
  let P := Prolong.std K ι v
  refine ⟨hp, ht, hc, hu P, ?_⟩
  have e : P.locFin ((WeilDegree.frob P.W)⁻¹, 1) = (P.locFin (WeilDegree.frob P.W, 1))⁻¹ := by
    rw [← map_inv]
    simp
  rw [euler_roots _ P, (hu P).eulerRoots_frob, roots_comp, e, URep.Class.toParam_mul,
    roots_mul, URep.Class.roots_toParam, URep.Class.roots_toParam,
    hp' _ P.mem_frobs, ht' _ P.mem_frobs]

variable [LocalReciprocity]

lemma local_L_ram {v : FinPlace F} (P : Prolong K ι v)
    {A : Param (P.W × SU2)} (hA : A.Unramified)
    {χ : LocalChar v.Comp} (hr : ¬χ.Unramified) :
    (A * finiteLine P χ).L = 1 := by
  rw [L, hA.eulerRoots_mul, finiteLine_roots, LocalChar.roots_eq_zero hr]
  simp

lemma ram [HasNonarchAdmissibility] [FiniteRS.PairTheory] [Satake.Classify]
    (hs : Standard F) (v) (h : Good π τ X v)
    (χ : LocalChar v.Comp) (hu : χ.IsUnitary) (hr : ¬χ.Unramified) (s : ℂ) :
    (gamma π τ v χ / geo X v χ).ord s = 0 := by
  have e : geo X v χ = 1 := by
    rw [geo, qFinite, dual_mul, finiteLine_dual,
      local_L_ram _ h.unram.dual (LocalChar.unramified_inv.not.mpr hr),
      local_L_ram _ h.unram hr, map_one, div_one]
  rw [e, div_one, gamma, dite_eq_left hu, RS.pairGamma_nonarch, HilbDual.toIrr_detTwist]
  exact FiniteRS.PairSpherical.ord_ram (hs.ne v)
    ((HilbDual.spherical_toIrr _).mpr h.p)
    ((HilbDual.spherical_toIrr _).mpr h.t) hr _

variable [HasFlath] [Satake.Law] [HasPicard K] [FullLocalPicard K]

lemma good_twist (v) (h : Good π τ X v)
    (χ : HeckeChar F) (hu : χ.IsUnitary) (hr : (χ.localComponent v).Unramified) :
    (X * globalLine K ι χ hu).euler.roots v =
      ((π.twist χ hu).satake v).tensor (τ.satake v) := by
  let P := Prolong.std K ι v
  rw [euler_roots _ P, URep.Class.toParam_mul, comp_mul, globalLine_fin, h.unram.eulerRoots_mul,
    ← euler_roots, h.roots, finiteLine_roots, hr.roots_eq, Multiset.tensor_comm,
    Multiset.singleton_tensor, π.satake_twist _ hu h.p hr, Multiset.map_mul_tensor]

variable [ParamFamily.EulerTheory] [RS.WeakFE F]
  (ha : Analytic K ι)

include ha

lemma total [NeZero n] [NeZero m] (χ : HeckeChar F) (hu : χ.IsUnitary)
    (S : Finset (FinPlace F))
    (hs : ∀ v ∉ S, Good π τ X v ∧ (χ.localComponent v).Unramified)
    (s : ℂ) :
    ∑ v ∈ Place.withInfinite S,
      (gamma π τ v (χ.localComponent v) / geo X v (χ.localComponent v)).ord s = 0 := by
  let D := (X * globalLine K ι χ hu).euler
  let Y := π.twist χ hu
  have h₁ v (hv : v ∉ S) : (Y.loc (.finite v)).Spherical ∧
      (τ.loc (.finite v)).Spherical ∧ (stdCharacter v.Comp).conductor = 0 := by
    obtain ⟨hg,hr⟩ := hs v hv
    refine ⟨?_, hg.t, hg.conductor⟩
    rw [show Y = π.twist χ hu from rfl, π.loc_twist χ hu]
    exact hg.p.laws.twist hr _
  obtain ⟨cd,cb,fe⟩ := RS.WeakFE.eqn Y τ S h₁ D D.bar
    (fun v hv ↦ good_twist π τ X _ (hs v hv).1 χ hu (hs v hv).2) (fun _ _ ↦ rfl)
  obtain ⟨_, ε, hε⟩ := ha (X * globalLine K ι χ hu)
  rw [← compare_total cd cb (ord_bar cd hε) S _ fe s]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (MerUnits.ord · s) ?_
  rw [geo_hecke _ _ χ hu, ratio, gamma, dite_eq_left (hu.localComponent v), ← π.loc_twist χ hu,
    div_div_eq_mul_div]

variable [FiniteRS.Theory] [FiniteRS.PairTheory] [HasNonarchAdmissibility] [Satake.Classify]
  [HasCoeff K] [PrimeDistribution K]
  (hs : Standard F) (hz : ArchShift) (he : CharacterExtension F) (hw : WeakCorrTo K ι N)

include hs hz he hw

lemma compare [NeZero n] [NeZero m] (hn : n ≤ N) (hm : m ≤ N)
    (v : Place F) (χ : LocalChar v.Comp) (hu : χ.IsUnitary) (s : ℂ) :
    (gamma π τ v χ).ord s = (geo (coeff K ι π * coeff K ι τ) v χ).ord s := by
  let X := coeff K ι π * coeff K ι τ
  have h : Comparison (Good π τ X) (fun w θ ↦ gamma π τ w θ / geo X w θ) := {
    often := often_good π τ hw hs hn hm
    shift w t z := by
      rw [gamma_shift π τ hs hz _ _ (by simp), geo_shift,
        ← map_div, MerUnits.ord_translate]
    total := total π τ X ha
    ram := ram π τ X hs
  }
  exact sub_eq_zero.mp (MerUnits.ord_div _ _ _ ▸ h.isolate he v χ hu s)

public theorem gammaLaw : GammaLaw K ι N where
  pair hn hm π τ v s := by
    rw [← gamma_one, ← geo_one]
    exact compare π τ ha hs hz he hw hn hm v 1 ContinuousMonoidHom.IsUnitary.one s
  arch hn hm π τ v χ hχ s := by
    have h := compare π τ ha hs hz he hw hn hm (.infinite v) χ hχ s
    rw [gamma, dite_eq_left hχ, RS.pairGamma_arch, geo, qInfinite, MerUnits.ord_div,
      MerUnits.ord_reflect] at h
    rw [ord_archGamma]
    exact h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
