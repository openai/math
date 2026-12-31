module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.CoeffSystem.ZetaFinal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Last
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.WD.WDArtin
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.CoefficientComparison
import all OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Conductor

/-!
# Duality, good places and incomplete products
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory GlobalLanglandsGroup
open scoped ComplexConjugate

variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {σ : E →+* ℂ} {ι : QpBar p ≃+* ℂ} {e : ClosureHom ℚ F}
  {P : Param (ZF K e)} {L : System F E} {m : ℕ}

private theorem data_eq (h : Witness L σ m ι P) :
    L.data σ m ι = P.locFamily.euler.translate (-(m:ℂ)/2) := by
  rw [← h.image.translate]
  simp [data, neg_div, EulerData.translate_translate]

open EulerData

omit [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData] in
private theorem bar_translate (D : EulerData F) :
    (D.translate (-(m:ℂ)/2)).bar = D.bar.translate (-(m:ℂ)/2) := by
  have hc (v : FinPlace F) : conj ((v.q:ℂ)^(-(-(m:ℂ)/2))) = ((v.q:ℂ)^(-(-(m:ℂ)/2))) := by
    rw [neg_div, neg_neg, ← Complex.ofReal_natCast]
    have e : (m:ℂ)/2 = (((m:ℝ)/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_cpow (by positivity), Complex.conj_ofReal]
  ext <;> simp [Multiset.map_map, map_ofNat, hc]

open WeilDegree in
private theorem good_pair [LocalWDTheory] [GeoAPI] [GlobalGeometric]
    (h : Witness L σ m ι P) {v : FinPlace F} (g : (L.rep σ m ι).Good v) :
    (P.locFin v).Unramified ∧
      ∀ z ∈ (L.rep σ m ι).gFrobRoots v, ‖ι z‖ = (v.q : ℝ) ^ ((m:ℝ)/2) := by
  have G := L.geometric σ m ι
  have r := G.wd_unramified g
  have u : ((P.locFin v).twist (-(m:ℂ)/2)).Unramified := by
    rw [← Param.artin_eq_zero, ← (h.finite v).artin, r.artin]
  have b : (P.locFin v).Unitary := h.unitary.comp _
  refine ⟨(Param.unramified_twist ..).mp u, fun z hz => ?_⟩
  have hm : ι z ∈ ((P.locFin v).twist (-(m:ℂ)/2)).eulerRoots := by
    rw [← (h.finite v).roots, r.eulerRoots, G.wd_roots_frob_inv g]
    exact Multiset.mem_map.mpr ⟨_, hz, rfl⟩
  rw [u.eulerRoots_frob] at hm
  rw [b.norm_root_twist _ hm, Real.rpow_def_of_pos (by exact_mod_cast v.q_pos)]
  have e : q (LocalWeil v.Comp) = v.q := v.resCard_comp
  congr 1
  change _ * HasTime.time (frob (LocalWeil v.Comp))⁻¹ = _
  rw [time_eq, e]
  simp
  ring

variable [HasCoeff K] [ParamCorr K] [Corr K] [IsobarSatake] [Uniqueness]
  [Stabilizers K] [WeakCorr K]

private theorem dual_iso {j : ℕ} (h : Witness L σ m ι P)
    (g : Witness L.dual σ j ι P.dual)
    {A} (hm : L.Matches σ m ι A) :
    L.dual.Matches σ j ι A.dual := by
  rw [g.matches_iff, ← h.matches_iff.mp hm]
  simp only [Isobar.globalParam, Isobar.coeff_dual, URep.Class.toParam_dual]

variable [GeoAPI] [GlobalGeometric] [GlobalPure]
  [FiniteTransfer] [FinMatch K] [ArchMatch K] [Weak K] [ArchAPI K]
  [LiftAPI K] [SatakeAPI K] [ParameterRH K] [LocCompatible K]
  [GlobalTrace] [LocSM1 K]

variable (K)
include K

theorem System.addenda [ParamFamily.EulerTheory] [WeakRec K] : L.Addenda σ m ι := by
  let e := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨P,h⟩ := Witness.exists_witness (L := L) (σ := σ) (m := m) (ι := ι) K e
  have g := Witness.of_satake h.unitary.dual h.satake_dual
  have hd : L.dual.data σ m ι = (L.data σ m ι).bar := by
    rw [data_eq h, data_eq g, bar_translate, Param.locFamily_dual,
      ParamFamily.eulerLaws.euler_dual]
    exact ⟨fun _ => h.unitary.comp _, fun _ => h.unitary.comp _⟩
  refine ⟨?_, hd, ?_, dual_iso h g, ?_, ?_⟩
  · intro v
    rw [(h.finite v).artin]
    exact artin_nat K _ _
  · intro v
    rw [poly_roots, poly_roots, hd, Polynomial.map_multiset_prod]
    simp [Multiset.map_map]
  · intro A hm
    rw [ParamCorr.params K e, h.matches_iff.mp hm, data_eq h]
  · intro A hm S
    rw [ParamCorr.params K e, h.matches_iff.mp hm, data_eq h, omit_translate]
    have c := h.image.law.central.continuation.omit S
    exact ⟨c.translate _, c, c.L_translate _⟩

open _root_.Filter

namespace CoeffSystem

theorem final_claim [LocalWDTheory]
    {L : CoeffSystem F E} {d : ℕ}
    (a : L.LocalResult σ d)
    (cof : ∀ᶠ v in cofinite, Nonempty (L.GoodModel σ v))
    (ur : ∀ (A : Isobar F) v, (A.params.finite v).Unramified →
      A.Unramified v ∧ A.params.euler.roots v = A.satake v) :
    L.Final σ d ι := by
  let e := ClosureHom.of (algebraMap ℚ F)
  choose P h using fun m =>
    Witness.exists_witness (L := L.system) (σ := σ) (m := m) (ι := ι) K e
  refine ⟨?_, reflect_pair K a cof _ _, ?_, ?_⟩
  · intro i j A hij
    apply dual_iso (h i)
    exact Witness.of_satake (h i).unitary.dual (satake_pair a cof hij (h i).satake)
  · intro m v M away
    exact (good_pair (h m) ⟨away, a.unramified ι M away m⟩).2
  · intro m v A M hm
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (v.p.val+1)
    have away : v.p.val ≠ q := Nat.ne_of_lt hq
    have : Fact q.Prime := ⟨hp⟩
    obtain ⟨κ⟩ := exists_padic_complex_equiv q
    apply ur
    rw [ParamCorr.params K e, (h m).matches_iff.mp hm]
    exact (good_pair ((h m).switch κ) ⟨away, a.unramified κ M away m⟩).1

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
