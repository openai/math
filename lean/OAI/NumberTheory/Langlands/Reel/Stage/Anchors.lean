module

public import OAI.NumberTheory.Langlands.BlochKato.Movie.Produced
public import OAI.NumberTheory.Langlands.Reel.Stage.Wing
public import OAI.NumberTheory.Langlands.MotionDensity

/-! # A supply of anchors -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Stage
open Set _root_.Filter BlochKato

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [PrimeDistribution K] {O : Origins K}

lemma shoot {C : Reel K} (r : C.Realizes O) (co : C.goodᶜ.Finite)
    (t : ℝ) (u : AbsGal ℚ) :
    ∃ p ∈ C.good, t < logPrime p ∧ ∃ f,
      (C.F 1).proj f = (C.F 1).proj u ∧
      ∀ k, IsConj (C.initial k p) ((C.F k).proj f) := by
  have far : Tendsto logPrime cofinite atTop := by
    have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
      Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  have all (x : K) : x ∈ KF K (.id ℚ) := (mem_KF ..).mpr ⟨GalCompact.gal K x,by simp⟩
  let A : Set (ZF K (.id ℚ)) := {z | ∃ p ∈ C.good, t < logPrime p ∧ IsConj (C.lift p) z.2.val}
  have H : TimeGroup.HorizonHits A := by
    apply horizonHits_of_frobs
    have d := FinPlace.ratEquiv.injective.tendsto_cofinite.mono_left degreeOne_le_cofinite
    filter_upwards [d (show C.good ∈ cofinite from co), (far.comp d).eventually (eventually_gt_atTop t)]
      with v hv tv
    let p := FinPlace.ratEquiv v
    have e : (O.point p).rational = v := (O.rational p).trans (by rw [show FinPlace.ratEquiv.symm p = v from FinPlace.ratEquiv.symm_apply_apply v])
    refine ⟨(Multiplicative.ofAdd (Real.log v.q),⟨C.lift p,all _⟩),
      ⟨rfl,O.point p,e,?_⟩, fun g => ⟨p,hv,tv,isConj_iff.mpr ⟨g,rfl⟩⟩⟩
    change (_,C.lift p) ∈ (O.point p).D
    rw [r.lift]
    have m := (O.point p).displacement_mem
    rw [e,Place.finite_period] at m
    exact m
  let g := GalCompact.gal K
  let U : Set (ZF K (.id ℚ)) :=
    {z | (C.F 1).proj (g z.2.val)⁻¹ = (C.F 1).proj u}
  have ho : IsOpen U :=
    (isOpen_discrete {(C.F 1).proj u}).preimage
      ((C.F 1).continuous_proj.comp (g.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).inv)
  have hn : U.Nonempty := by
    obtain ⟨x,hx⟩ := GalCompact.gal_surjective K u⁻¹
    exact ⟨(1,⟨x,all x⟩),show (C.F 1).proj (GalCompact.gal K x)⁻¹ = _ by rw [hx,inv_inv]⟩
  obtain ⟨s,z,⟨p,a,d,e⟩,m⟩ := (H ho hn).exists
  change (C.F 1).proj (g (1*z.2.val))⁻¹ = _ at m
  rw [one_mul] at m
  refine ⟨p,a,d,_,m,fun k => ?_⟩
  rw [initial,phi,C.label_proj,map_inv]
  obtain ⟨x,e⟩ := isConj_iff.mp e
  change IsConj ((C.F k).proj (g (C.lift p)))⁻¹ _
  rw [← e]
  refine isConj_iff.mpr ⟨(C.F k).proj (g x),?_⟩
  simp [mul_assoc]

lemma Perch.anchors {n m} (B : Movie K n m) (v : B.Sound) (r : B.C.Realizes O)
    {b : Stage (integers B.D.K) (AbsGal ℚ) n m} {l u}
    (h : b.Perch u l B.τ B.Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∃ p, B.Anchor δ p ∧ t < logPrime p := by
  refine ⟨_,chance_pos B.C,fun t => ?_⟩
  obtain ⟨p,hp,d,f,e,c⟩ := shoot r v.quality.cofinite t u
  have a k := h.perch_pair f e (c k)
  refine ⟨p,⟨hp,fun k => (a k).1,fun ε hε => ?_⟩,d⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (logPrime p / ε)
  filter_upwards [h.toCentered.thinning v.pos N] with k hk x
  obtain ⟨_,h⟩ := (a k).2
  exact lt_of_not_ge fun ge =>
    ((div_lt_iff₀ hε).mp (hN.trans (Nat.cast_lt.mpr (hk h)))).not_ge
      ((mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg _)).trans (B.C.kinCell_bound k p x))

end OAI.NumberTheory.Langlands.Reel.Stage
