module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.ClassUnique
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Reading the conditional measure from any element of the slice. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open _root_.MeasureTheory TimeGroup _root_.Filter _root_.Topology Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (f : K →ₜ* G)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable {ι} {v : FinPlace F}

public theorem representative (hg : Good f v.p) {j : ℕ+} {z : ZF K ι}
    (hz : z ∈ placeSlice K ι v (primeTime (v.p,j))) :
    post f ι v j = classLaw f ι (f z.2) := by
  obtain ⟨ht,x,hx,hz⟩ := hz
  rw [single_class f hg j x hx]
  congr 1
  let n : ℤ := (j:ℕ)
  have hr := (FinPlace.ratEquiv.symm v.p).q_rat
  rw [FinPlace.p_ratEquiv_symm] at hr
  have h : ((Multiplicative.ofAdd (n * Real.log (FinPlace.ratEquiv.symm v.p).q),z.2) :
      TimeGroup K) ∈ x.D := by
    have h1 : n * Real.log (FinPlace.ratEquiv.symm v.p).q = z.1.toAdd := by
      rw [ht, primeTime, logPrime, hr]
      exact_mod_cast rfl
    rw [h1]
    exact hz
  simpa [motion,n] using goodPrime.displacement_zpow hg (rat (v := v) (ι := ι) hx) n h

public theorem representative_one (hs : v ∈ simple f) {z : ZF K ι}
    (hz : z ∈ frobs K ι v) : post f ι v 1 = classLaw f ι (f z.2) := by
  apply representative f hs.1
  rw [primeTime_one, logPrime, ← hs.2]
  exact hz

variable (ι)

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
public theorem slice_exists (r : FinPlace F × ℕ+) :
    (placeSlice K ι r.1 (primeTimeK r)).Nonempty := by
  rw [nonempty_placeSlice, Place.times]
  exact ⟨(r.2 : ℕ), by simp [primeTimeK, FinPlace.logNorm]⟩

public theorem in_region (p : Nat.Primes × ℕ+) (hg : Good f p.1)
    (r) (hr : r ∈ powersOver F p) :
    (post f ι r.1 p.2).support ⊆ region f ι := by
  rw [mem_powersOver] at hr
  subst p
  obtain ⟨z,hz⟩ := slice_exists (K:=K) ι r
  rw [← primeTime_primeBelow] at hz
  rw [representative f hg (j:=(primeBelow r).2) hz, class_support]
  rintro _ ⟨k,rfl⟩
  let y := k * z.2 * k⁻¹
  exact ⟨y,y.prop,by simp [y]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
