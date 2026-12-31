module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Oscillator
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.AdicCompletion.Topology

/-! # Lifting through the ideal of small elements -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc

open ArithmeticGeometry.Langlands

open Function

/-- Smooth lifting for exhaustion by adically complete ideals. -/
lemma smooth_lift {R B C A : Type*} [CommRing R] [CommRing B] [CommRing C] [CommRing A]
    [Algebra R B] [Algebra R C] [Algebra R A] [Algebra.Smooth R A]
    (ρ : B →ₐ[R] C) (hs : Surjective ρ)
    (hc : ∀ t : Set B, t.Finite → t ⊆ RingHom.ker ρ →
      ∃ I : Ideal B, IsAdicComplete I B ∧ I ≤ RingHom.ker ρ ∧ t ⊆ I)
    (f : A →ₐ[R] C) : ∃ g, ρ.comp g = f := by
  obtain ⟨n,d,hd,s,he⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  choose a ha using fun i => hs (f (d (MvPolynomial.X i)))
  let g := MvPolynomial.aeval (R := R) a
  have e : ρ.comp g = f.comp d := by
    ext i
    simp [g,ha]
  obtain ⟨I,_,sub,dies⟩ := hc _ (s.finite_toSet.image g) (by
    rintro _ ⟨x,hx,rfl⟩
    have ex : d x = 0 := by
      change x ∈ RingHom.ker d.toRingHom
      rw [← he]
      exact Submodule.subset_span hx
    change (ρ.comp g) x = 0
    rw [e,AlgHom.comp_apply,ex,map_zero])
  let z := (Ideal.Quotient.mkₐ R I).comp g
  have h : RingHom.ker d.toRingHom ≤ RingHom.ker z.toRingHom := by
    rw [← he]
    refine Submodule.span_le.mpr fun x hx => ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (dies ⟨x,hx,rfl⟩)
  obtain ⟨j,hj⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (d.liftOfSurjective hd z h)
  refine ⟨j, AlgHom.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hd y
  change _ = (f.comp d) x
  rw [← e]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
  refine sub (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  rw [map_sub,sub_eq_zero]
  change (((Ideal.Quotient.mkₐ R I).comp j).comp d) x = z x
  rw [hj,d.liftOfSurjective_comp]

variable {G : Ground} {F : FieldOver G} (Q : Osc F)

lemma mem_scale (π : unitBall F.K) (hπ : 0 < ‖π‖) (x : Q.ball) :
    x ∈ Ideal.span {Q.incl.ball π} ↔ ‖x‖ ≤ ‖π‖ := by
  change _ ↔ ‖(x : Q.B)‖ ≤ ‖(π : F.K)‖
  change 0 < ‖(π : F.K)‖ at hπ
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    change ‖algebraMap F.K Q.B π * (y : Q.B)‖ ≤ _
    rw [← Algebra.smul_def, norm_smul]
    exact mul_le_of_le_one_right hπ.le y.property
  · intro hx
    refine ⟨⟨(π : F.K)⁻¹ • (x : Q.B), ?_⟩, ?_⟩
    · change ‖_‖ ≤ 1
      rw [norm_smul, norm_inv, inv_mul_le_one₀ hπ]
      exact hx
    · apply Subtype.ext
      change _ = algebraMap F.K Q.B π * _
      rw [← Algebra.smul_def]
      exact (smul_inv_smul₀ (norm_pos_iff.mp hπ) (x : Q.B)).symm

lemma adic_scale (π : unitBall F.K) (hπ : 0 < ‖π‖) (hs : ‖π‖ < 1) :
    IsAdic (Ideal.span {Q.incl.ball π}) := by
  let I := Ideal.span {Q.incl.ball π}
  have eq (n : ℕ) :
      (↑(I^n) : Set Q.ball) = Metric.closedBall 0 (‖π‖ ^ n) := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, SetLike.mem_coe]
    unfold I
    have hpow : ‖π ^ n‖ = ‖π‖ ^ n := norm_pow (π : F.K) n
    rw [Ideal.span_singleton_pow, ← map_pow, Q.mem_scale _ (by rw [hpow]; exact pow_pos hπ _), hpow]
  refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs' => ?_⟩
  · rw [eq n]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_pos hπ _).ne'
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hs'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hs
    exact ⟨n, by rw [eq n]; exact (Metric.closedBall_subset_ball hn).trans h⟩

lemma narrow {J : Ideal Q.ball} (h : ∀ x, x ∈ J ↔ ‖x‖ < 1)
    (t : Set Q.ball) (ht : t.Finite) (hj : t ⊆ J) :
    ∃ I : Ideal Q.ball, IsAdicComplete I Q.ball ∧ I ≤ J ∧ t ⊆ I := by
  have hj' : insert 0 t ⊆ J := Set.insert_subset (show 0 ∈ J from J.zero_mem) hj
  obtain ⟨x,hx,max⟩ := Set.exists_max_image _ norm (ht.insert 0) (Set.insert_nonempty ..)
  obtain ⟨r,hr,hr1⟩ := exists_between ((h x).mp (hj' hx))
  obtain ⟨d,rfl⟩ := exists_pRad_eq G.p ((norm_nonneg _).trans_lt hr)
  obtain ⟨q,hq,hqd⟩ := exists_rat_btwn (show 0 < d from pRad_lt_pRad.mp
    (by rw [pRad_zero]; exact hr1))
  have h₁ : ‖F.scale q‖ < 1 := by
    rw [F.norm_scale, ← pRad_zero G.p, pRad_lt_pRad]; exact hq
  let π : unitBall F.K := ⟨F.scale q,h₁.le⟩
  have h₀ : 0 < ‖π‖ := norm_pos_iff.mpr (fun e => F.scale_ne_zero q (congrArg Subtype.val e))
  exact ⟨_,(Q.adic_scale π h₀ h₁).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩,
    fun y hy => (h _).mpr (((Q.mem_scale _ h₀ _).mp hy).trans_lt h₁),
    fun y hy => (Q.mem_scale _ h₀ _).mpr <|
      ((max _ (Set.mem_insert_of_mem _ hy)).trans hr.le).trans
        ((pRad_strictAnti G.p hqd).le.trans (F.norm_scale q).symm.le)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
