module
public import OAI.NumberTheory.Langlands.BdRPlus.Ainf
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.Xi

/-!
# B_dR as completion of W(O^flat)[1/p]
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

namespace deRham

open ArithmeticGeometry.Langlands

variable [Theta] [TLaws] [Divisors]

abbrev circle (p : ℕ) [Fact p.Prime] := Bt p (Cp p) .unit

abbrev incl (p : ℕ) [Fact p.Prime] : AinfC p →+* circle p := B.ofWitt ..

abbrev ξ (p : ℕ) [Fact p.Prime] := incl p (Ainf.xi p)

omit [TLaws] [Divisors] in
lemma lift_theta {x : circle p} (hx : ‖x‖ ≤ 1) :
    ∃ a, theta p _ (incl p a) = theta p _ x ∧ ‖incl p a‖ ≤ ‖x‖ := by
  obtain ⟨y,hy⟩ := Tilt.surjective_sharp (p := p) (theta p _ x)
  have le : ‖y‖ ≤ ‖x‖ := by rw [← Tilt.norm_sharp,hy]; exact norm_theta_le x
  let z : unitBall _ := ⟨y,le.trans hx⟩
  refine ⟨WittVector.teichmuller p z,?_⟩
  unfold incl
  rw [B.ofWitt_teichmuller,theta_teich,B.norm_unit,B.gauss_teich
    (Region.mem_unit.mpr rfl) _ (fun _ => z.property),Real.rpow_one]
  exact ⟨hy,le⟩

omit [TLaws] in
lemma assoc : Associated (ξ p) (t ..) := by
  rw [ξ,incl,ofWitt_xi]
  exact (associated_xi_xiP _).trans associated_xiP_t_unit

lemma small (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : circle p, ‖x‖ ≤ δ →
      ∃ a, ξ p ^ n ∣ x - incl p a := by
  induction n with
  | zero => exact ⟨1,one_pos,fun x _ => ⟨0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨δ,pos,ih⟩ := ih
    have hξ : 0 < ‖ξ p‖ := norm_pos_iff.mpr (assoc.ne_zero_iff.mpr t_ne_zero)
    refine ⟨min 1 (‖ξ p‖ * δ),by positivity,fun x hx => ?_⟩
    obtain ⟨a,ha,ha'⟩ := lift_theta (hx.trans (min_le_left ..))
    have d : ξ p ∣ x - incl p a := by
      rw [assoc.dvd_iff_dvd_left,← theta_eq_zero_iff,map_sub,ha,sub_self]
    obtain ⟨y,hy⟩ := d
    have le : ‖y‖ ≤ δ := by
      rw [← mul_le_mul_iff_right₀ hξ,← norm_mul,← hy,sub_eq_add_neg]
      apply le_trans _ (hx.trans (min_le_right ..))
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le le_rfl (by rwa [norm_neg]))
    obtain ⟨b,hb⟩ := ih y le
    refine ⟨a + Ainf.xi p * b,?_⟩
    rw [pow_succ',map_add,map_mul,← sub_sub,hy,← ξ,← mul_sub]
    exact mul_dvd_mul_left _ hb

variable [PeriodRings] [PeriodRingModel] [PeriodRealization]

def integral (n : ℕ) (x : BdRPlus p) : Prop :=
  ∃ a, BdRPlus.t p ^ n ∣ x - BdRPlus.ofAinf p a

lemma eventual_integral (n : ℕ) :
    ∀ᶠ x in 𝓝 (0 : circle p), integral n (BdRPlus.ofCircle p x) := by
  obtain ⟨δ,hδ,h⟩ := small (p := p) n
  filter_upwards [Metric.ball_mem_nhds (0 : circle p) hδ] with x hx
  obtain ⟨a,d⟩ := h x (by simpa using (Metric.mem_ball.mp hx).le)
  rw [assoc.pow_pow.dvd_iff_dvd_left] at d
  refine ⟨a,?_⟩
  rw [← BdRPlus.ofCircle_t,← map_pow,BdRPlus.ofAinf_apply,← map_sub]
  exact map_dvd _ d

abbrev rationals (p : ℕ) [Fact p.Prime] := AinfQ p (Cp p)

abbrev map (p : ℕ) [Fact p.Prime] : rationals p →ₐ[ℚ_[p]] BdRPlus p :=
  (BdRPlus.ofCircle p).comp (B.ofLaurent p _ _)

abbrev xiQ (p : ℕ) [Fact p.Prime] : rationals p :=
  Laurent.of (Ainf.xi p)

omit [TLaws] [Divisors] in
lemma map_of (a : AinfC p) :
    map p (Laurent.of a) = BdRPlus.ofAinf p a := by
  rw [map, AlgHom.comp_apply,B.ofLaurent_of,BdRPlus.ofAinf_apply]

omit [TLaws] [Divisors] in
lemma theta_map (x) :
    BdRPlus.theta p (map p x) = Ainf.thetaQ p _ x := by
  rw [map,AlgHom.comp_apply,BdRPlus.theta_ofCircle,theta_ofLaurent]

omit [TLaws]

lemma associated : Associated (map p (xiQ p)) (BdRPlus.t p) := by
  rw [xiQ,map_of]
  exact BdRPlus.associated_ofAinf_xi p

lemma complete : CompleteDVR (BdRPlus.theta p) (map p (xiQ p)) where
  surjective := (BdRPlus.dvr p).surjective
  eq_zero_iff x := by rw [associated.dvd_iff_dvd_left,(BdRPlus.dvr p).eq_zero_iff]
  pow_ne_zero n := associated.pow_pow.ne_zero_iff.mpr ((BdRPlus.dvr p).pow_ne_zero n)
  adic := by
    have e : Ideal.span {map p (xiQ p)} = Ideal.span {BdRPlus.t p} := by
      ext
      rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton,associated.dvd_iff_dvd_left]
    rw [e]
    exact (BdRPlus.dvr p).adic

omit [Divisors] in
lemma principal : PrincipalPoint ((BdRPlus.theta p).comp (map p)) (xiQ p) where
  surjective y := by
    obtain ⟨x,rfl⟩ := Ainf.thetaQ_surjective p (Cp p) y
    exact ⟨x,theta_map x⟩
  eq_zero_iff x := by
    rw [AlgHom.comp_apply,theta_map]
    exact (Ainf.generator_xi p).thetaQ_eq_zero x

theorem kernel (n : ℕ) (x : rationals p) :
    BdRPlus.t p ^ n ∣ map p x ↔ xiQ p ^ n ∣ x := by
  rw [← associated.pow_pow.dvd_iff_dvd_left]
  exact principal.pow_dvd_map (map p) (fun _ => rfl) complete x n

theorem dense (n : ℕ) (x : BdRPlus p) :
    ∃ a, BdRPlus.t p ^ n ∣ x - map p a := by
  obtain ⟨a,h⟩ := principal.approx (map p) (fun _ => rfl) complete x n
  exact ⟨a,associated.pow_pow.dvd_iff_dvd_left.mp h⟩
