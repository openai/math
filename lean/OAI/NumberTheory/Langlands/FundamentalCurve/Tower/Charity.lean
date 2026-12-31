module

public import OAI.NumberTheory.Langlands.MotionEval.Anchor
public import OAI.NumberTheory.Langlands.Absorption
public import OAI.NumberTheory.Langlands.DonorLaws
public import OAI.NumberTheory.Langlands.ArtinContact
import OAI.NumberTheory.Langlands.CrownInertia
import OAI.NumberTheory.Langlands.PrimeLie

/-! Donors at arithmetic evaluations. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticGeometry.Langlands

open _root_.Filter Multiplicative

variable [HaveStabCompat] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

public theorem absorption [SecondCountableTopology T.K]
    [HasContact T.K] [ArtinContact T.K] :
    Absorption T.K where
  frobenius {p} ω := by
    obtain ⟨k,hk⟩ := ω.anchor.exists_displacement
    obtain ⟨g,hg,e⟩ := ω.anchor.inertia_cyclo ω.rational_anchor
      (cyclo ℚ p (GalCompact.gal T.K k))⁻¹
    rw [ω.stab_anchor]
    refine ⟨_, ?_, ω.anchor.D.mul_mem hk hg, ?_⟩
    · simp [ω.rational_anchor,FinPlace.q_rat]
    · intro x n h
      change GalCompact.gal T.K (k*g) x = x
      trans (1 : AbsGal ℚ) x
      · rw [cyclo_spec p _ _ h,cyclo_spec p _ _ h,map_one,map_mul,map_mul,e,mul_inv_cancel]
      · rfl
  inertia d a := by
    rw [d.ω.stab_anchor]
    exact d.ω.anchor.inertia_cyclo d.ω.rational_anchor a

open _root_.Topology

variable [PrimeDistribution T.K]

private lemma late (S : Finset Nat.Primes) (t : ℝ) {R : Set T.K} (h : R ∈ 𝓝 1) :
    ∀ᶠ p in degreeOne ℚ, p.p ∉ S ∧ t < Real.log p.q ∧ goodPrime T.K p R := by
  have hp : ∀ᶠ p : FinPlace ℚ in cofinite, p.p ∉ S :=
    eventually_cofinite.mpr
      ((S.finite_toSet.preimage FinPlace.p_injective.injOn).subset fun _ h => not_not.mp h)
  exact (hp.and ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite) |>.eventually
      (eventually_gt_atTop t)).and (eventually_goodPrime h))).filter_mono degreeOne_le_cofinite

public theorem donorLaws [Absorption T.K] : DonorLaws T.K where
  horizon S t U hu hn := by
    let i := ZF.rational T.K (.id ℚ)
    obtain ⟨x,hx⟩ := hn
    have c : Continuous fun b : T.K × ZF T.K (.id ℚ) => (1,b.1) * i b.2 :=
      (continuous_const.prodMk continuous_fst).mul (i.continuous.comp continuous_snd)
    obtain ⟨R,hr,V,hv,h⟩ := mem_nhds_prod_iff.mp
      ((hu.preimage c).mem_nhds (x := (1,i.symm x)) (by
        change 1 * x ∈ U
        rwa [one_mul]))
    filter_upwards [PrimeDistribution.hits (.id ℚ) isOpen_interior
      ⟨_,mem_interior_iff_mem_nhds.mpr hv⟩ (late T S t hr)] with r q
    obtain ⟨p,⟨ns,hp,good⟩,z,⟨time,y,hy,hz⟩,v⟩ := q
    obtain ⟨ω,rfl⟩ := MotionEval.anchored (p := p.p) (hy.trans (congrArg _ (FinPlace.ratEquiv.symm_apply_apply p).symm))
    let d := ω.donor
    rw [FinPlace.q_rat] at hp time
    have t' : (i z).1 = d.F.1 := toAdd.injective (time.trans d.time.symm)
    have hk : d.F ∈ ω.anchor.D := by
      change d.F ∈ ω.anchor.D.toSubgroup
      rw [← ω.stab_anchor]
      exact d.mem
    obtain ⟨g,e⟩ : ∃ g, d.F * (i z)⁻¹ = (1,g) :=
      ⟨_,Prod.ext (by simp [t']) rfl⟩
    have gR := good ω.anchor hy g (e ▸ ω.anchor.D.mul_mem hk
      (ω.anchor.D.inv_mem (show i z ∈ ω.anchor.D from hz)))
    refine ⟨d.F,⟨d,⟨ns,hp⟩,rfl⟩,?_⟩
    rw [mul_inv_eq_iff_eq_mul.mp e, ← mul_assoc,
      show (ofAdd (-r),1) * (1,g) = (1,g) * (ofAdd (-r),1) by simp,mul_assoc]
    exact @h (_,_) ⟨gR, interior_subset v⟩
  cofinal L := by
    have h : ∀ᶠ p in cofinite, goodPrime T.K (FinPlace.ratEquiv.symm p) {k | L.proj k = 1} :=
      FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually
        (eventually_goodPrime_ker L.proj)
    refine ⟨(eventually_cofinite.mp h).toFinset,subtotal_le
      (isClosed_eq L.proj.continuous continuous_const) (fun p hp ω k hk => ?_)⟩
    simp at hp
    rw [ω.stab_anchor] at hk
    exact hp _ ω.rational_anchor _ hk

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
