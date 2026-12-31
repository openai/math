module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
public import OAI.NumberTheory.Langlands.ArtinContact
import OAI.NumberTheory.Langlands.DArtin
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.MotionArc.Arc
import OAI.NumberTheory.Langlands.FundamentalCurve.ArtinKF
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostRep
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.ClassUnique
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Carrying Galois levels gives the criterion for degree one. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open Set _root_.Filter GalCompact Multiplicative

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {G : Type} [Group G] [TopologicalSpace G] {f : K →ₜ* G}
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

theorem carries_kernel (hc : Carries f F) {k} (hk : f k = 1) : k ∈ KF K ι := by
  obtain ⟨E,⟨e⟩,he⟩ := hc
  obtain ⟨a,_⟩ := MotionArc.exists_arc K ι E.base (.of e)
  let x := a.k⁻¹ * k * a.k
  have hx : x ∈ (KF K E.base).toSubgroup := by
    rw [kf_GField]
    exact he (show f x = 1 by simp [x,hk])
  have : a.k * x * a.k⁻¹ ∈ KF K ι := a.conjugate_mem ⟨x,hx⟩
  simpa [x, mul_assoc] using this

theorem of_period (v : FinPlace F) (h : logPrime v.p ∈ v.toPlace.times) :
    v.q = v.p.val := by
  rw [Place.finite_times] at h
  obtain ⟨k,hk⟩ := h
  change k • Real.log (v.q:ℝ) = logPrime v.p at hk
  rw [zsmul_eq_mul] at hk
  have hp := logPrime_pos v.p
  have hp' : 0 < (v.p.val:ℝ) := by exact_mod_cast v.p.property.pos
  by_contra! hne
  have lt : logPrime v.p < Real.log (v.q:ℝ) :=
    Real.log_lt_log hp' (by exact_mod_cast v.p_le_q.lt_of_ne (Ne.symm hne))
  have hpos : 0 < k := by
    have : (0:ℝ) < k := pos_of_mul_pos_left (hp.trans_eq hk.symm) (hp.trans lt).le
    exact_mod_cast this
  have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith

variable [Stabilizers K]

theorem degree_one (hc : Carries f F) (v : FinPlace F) (hg : Good f v.p) (x)
    (hx : x ∈ placeFiber K ι v) :
    motion f x ∈ region f ι ↔ v.q = v.p.val := by
  have hr := rat hx
  have hq : (FinPlace.ratEquiv.symm v.p).q = v.p.val := by
    rw [FinPlace.q_rat, FinPlace.p_ratEquiv_symm]
  have ht := x.place_times ι (logPrime v.p)
  rw [(mem_placeFiber ..).mp hx] at ht
  constructor
  · rintro ⟨k,hk,hk'⟩
    have hy : x.displacement ∈ KF K ι := by
      have hy : k⁻¹ * x.displacement ∈ KF K ι := carries_kernel ι hc (by simp [hk',motion])
      simpa using (KF K ι).mul_mem hk hy
    refine of_period v (ht.mpr ⟨(ofAdd _,⟨x.displacement,hy⟩),?_,rfl⟩)
    have hd := x.displacement_mem
    rw [hr,Place.finite_period,hq] at hd
    exact hd
  · intro he
    obtain ⟨z,hz,htz⟩ := ht.mp (by
      rw [logPrime, ← he]
      exact v.toPlace.period_mem_times)
    refine ⟨z.2,z.2.prop,(goodPrime.displacement_eq hg hr ?_).symm⟩
    rw [hq, ← show logPrime v.p = Real.log (v.p.val:ℝ) from rfl, ← htz]
    exact hz

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [ArtinContact K]

theorem unram (hc : Carries f F) (v : FinPlace F) (hg : Good f v.p) :
    v.ramIdx ℚ = 1 := by
  obtain ⟨E,⟨e⟩,he⟩ := hc
  have hp : v.p ∉ ramPrimes E := by
    rw [← LieQuotient.good_artin K, LieQuotient.good_iff, LieQuotient.kernel_artin]
    exact fun x hx k hk => he (hg x hx k hk)
  let : Algebra F E := e.toAlgebra
  obtain ⟨w,hw⟩ := FinPlace.restrict_surjective (algebraMap F E) v
  have hpw : v.p = w.p := by
    rw [← hw]; exact w.p_restrict _
  have h : w.ramIdx ℚ = 1 := by
    by_contra! h
    exact hp ⟨w,hpw.symm,h⟩
  rw [FinPlace.ramIdx_tower ℚ hw] at h
  exact Nat.eq_one_of_dvd_one ⟨_,h.symm⟩

public theorem service [PrimeDistribution K] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] : Service f ι where
  cofinite := FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually
    (eventually_goodPrime_ker f)
  motion_cont := motion_cont f
  cond_prob := cond_prob ι
  post_prob := post_prob f ι
  single_class := single_class f
  unram := unram
  degree_one := degree_one ι
  class_support := class_support f ι
  in_region := in_region f ι

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
