module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MonodromyGradings
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AntipodalFiltrations

/-!
# Homogeneous models of polarized nilpotent orbits

Real dilation of the monodromy weight splitting produces an associated
graded flag which is itself a polarized nilpotent orbit on the positive
cone. The limiting Hodge grading determines the dilation generator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix OAI.LinearAlgebra MumfordTate.Spec MumfordTate.Spec.ODE Topology
open Filter hiding map_sup map_inf
open scoped Matrix.Norms.Operator ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
open Complex (I)

variable {n : Type} [Fintype n] [DecidableEq n]
variable {B : Pairing n}

open Groups (IsRationalPoint)

variable {r : Type} [Fintype r]

/-- Exact orbit of antipodal flags. -/
structure PolarizedNilpotentOrbit (B : Pairing n) (m : ℤ) (N : r → Mat n) (F : Filtration n) (c : ℝ) : Prop
    extends B.Logs N where
  rat (i) : IsRationalPoint ℚ (N i)
  pure (y : r → ℝ) : (∀ i, c < y i) → Antipodal B m (push (shift N (imVec y)) F)
  lowers (i) : Lowers (N i) F

namespace PolarizedNilpotentOrbit

variable {m : ℤ} {N : r → Mat n} {F : Filtration n} {c : ℝ}
    (h : PolarizedNilpotentOrbit B m N F c)

include h

lemma isRationalPoint_sum : IsRationalPoint ℚ (∑ i, N i) :=
  Finset.sum_induction _ _ (fun _ _ => Groups.IsRationalPoint.add)
    Groups.isRationalPoint_zero (fun _ _ => h.rat _)

lemma isNilpotent_sum : IsNilpotent (∑ i, N i) := by
  rw [← lin_one]
  exact h.toLogs.nil_pencil _

lemma entrywiseConj_lin (y : r → ℝ) : entrywiseConj (lin N y) = lin N y := by
  simp only [lin, pencil, map_sum, entrywiseConj_smul, entrywiseConj_eq_of_rational (h.rat _),
    Complex.star_def, Complex.conj_ofReal]

lemma some_positive : ∃ g, IsUnit g ∧ B.Positive (push g F) :=
  ⟨_, shift_unit _ _, (h.pure _ (fun _ => lt_add_one _)).1⟩

lemma anti : Antitone F := by
  obtain ⟨_,u,p⟩ := h.some_positive
  exact fun _ _ le _ hx => (mulVec_mem_push_iff u).mp (p.anti le (mulVec_mem_push _ hx))

lemma top : ∃ p, F p = ⊤ := by
  obtain ⟨_,u,p⟩ := h.some_positive
  exact ⟨_, top_unique fun _ _ => (mulVec_mem_push_iff u).mp (p.top.ge Submodule.mem_top)⟩

lemma bot : ∃ p, F p = ⊥ := by
  obtain ⟨g,u,p⟩ := h.some_positive
  exact ⟨_, bot_unique fun _ hx => mulVec_injective_of_isUnit u (by
    rw [mulVec_zero]
    exact p.bot.le (mulVec_mem_push g hx))⟩

lemma orbit : ∃ f, Orbit B N f c ∧ f.fil = F := by
  obtain ⟨g,u,p⟩ := h.some_positive
  have hP : ProjectsFil _ _ := p.proj
  let f := (Fr.mk (B.P (push g F)) 1).act g⁻¹
  have eq : f.fil = F := by
    rw [Fr.fil_act, hP.fil, ← push_mul, mat_inv_mul u, push_one]
  exact ⟨f, {
    toLogs := h.toLogs
    valid := hP.valid.act (mat_inv_unit u)
    pos y hy := by rw [Fr.fil_atY, eq]; exact (h.pure y hy).1
    lowers i := by rw [eq]; exact h.lowers i
  }, eq⟩

lemma antipodal_ray {f} (o : Orbit B N f c) (e : f.fil = F) :
    ∀ᶠ t in atTop, Antipodal B m (o.ray 1 t).fil := by
  filter_upwards [eventually_gt_atTop c] with t ht
  rw [Orbit.ray, Fr.fil_atY, e]
  exact h.pure _ fun _ => by simpa

lemma exists_real_dilation (hc : RayControl) : ∃ Z : Orbit.Zoom B N, entrywiseConj Z.J.Y = Z.J.Y := by
  classical
  obtain ⟨f,o,e⟩ := h.orbit
  -- Retrieve the velocity-limit splitting as in R.Orbit
  obtain ⟨K,_,kc⟩ := o.splitting hc
  have hu : ∀ i, 0 < (1:r → ℝ) i := fun _ => zero_lt_one
  have hs : Single (∑ i, N i) (o.H 1) (o.A 1) := by
    rw [← lin_one]; exact o.single hu
  have skew : B.Skew (∑ i, N i) := by rw [← lin_one]; exact o.skew_lin _
  obtain ⟨J,hz⟩ := hs.splitting
  refine ⟨⟨J, .limit hz ((o.positive hu).mono fun t hp => (skew.lie hp.A_skew).real t),
    fun i => hs.graded hz _ ?_ ?_ (fun _ _ => K.lowers_mw (kc i))⟩, ?_⟩
  · rw [← lin_one]
    exact (commute_pencil_right N _ (h.comm i)).symm
  · exact (o.positive hu).mono fun t hp => hp.transverse_id (o.low _ t i) (h.skew i)
  · refine tendsto_nhds_unique_of_eventuallyEq ((continuous_entrywiseConj.tendsto _).comp hz) hz ?_
    filter_upwards [h.antipodal_ray o e] with t ht
    dsimp only [Function.comp_apply, velocity, Orbit.A]
    rw [entrywiseConj_smul, Complex.star_def, Complex.conj_ofReal,
      Ring.lie_def, map_sub, map_mul, map_mul, entrywiseConj_eq_of_rational h.isRationalPoint_sum, ht.conj_grading,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, add_sub_add_right_eq_sub]

/-- A homogeneous model: the associated graded of the flag, itself yielding
an antipodal nilpotent orbit (now over the full domain of positive imaginary
parameters). With bracket identity at its central slice. -/
lemma exists_homogeneous_model (hc : RayControl) :
    ∃ (J : SplitMW (∑ i, N i)) (G : Filtration n),
      entrywiseConj J.Y = J.Y ∧
      ⁅J.Y, ∑ i, N i⁆ = (-2:ℂ) • ∑ i, N i ∧
      (∀ i, ⁅J.Y, N i⁆ = (-2:ℂ) • N i) ∧
      J.AssociatedGradedFlag F G ∧ PolarizedNilpotentOrbit B m N G 0 ∧
      ⁅∑ i, N i, B.A (push (shift N (imVec 1)) G)⁆ = J.Y := by
  classical
  obtain ⟨f,o,e⟩ := h.orbit
  obtain ⟨Z,hY⟩ := h.exists_real_dilation hc
  have hu : ∀ i, 0 < (1:r → ℝ) i := fun _ => zero_lt_one
  obtain ⟨D,hl⟩ := Z.flag o hu hc
  have hD : Antipodal B m D := by
    refine Antipodal.of_projector_limit hl.positive hl.proj ?_
    filter_upwards [eventually_gt_atTop 0, h.antipodal_ray o e] with t ht ha
    rw [Orbit.Zoom.point, Fr.fil_act]
    refine ha.push_real (Z.iso ht) ?_
    rw [Orbit.Zoom.scaleMat, Z.J.dilation_eq ht, entrywiseConj_exp, entrywiseConj_smul,
      hY, Complex.star_def, Complex.conj_ofReal]
  let d := Fr.mk (B.P D) 1
  let g := d.atY N (-1)
  have p : ProjectsFil _ D := hl.positive.proj
  have fil : d.fil = D := p.fil
  have og : Orbit B N g 0 := o.resolved Z hc p.valid (fil.symm ▸ hl)
  have d_zero (s : Fr n) : (s.atY N 0).fil = s.fil := by
    rw [Fr.fil_atY, show imVec (0:r→ℝ) = 0 from funext fun _ => by simp [imVec],
      shift_zero, push_one]
  have cut : push (shift N (imVec 1)) g.fil = D := by
    rw [← Fr.fil_atY, h.toLogs.atY_atY, neg_add_cancel, d_zero, fil]
  refine ⟨Z.J, g.fil, hY, Z.comm_total, Z.comm, ?_, {
    toLogs := h.toLogs
    rat := h.rat
    lowers := og.lowers
    pure := ?_
  }, by rw [cut]; exact Z.bracket_limit o hl⟩
  · rw [← cut] at hl
    refine Z.J.associatedGradedFlag (shift_unit _ _) hl ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show (1:r → ℝ) = 0 + 1 by simp, Z.add_point o ht, Fr.fil_atY, zero_add]
    rw [Orbit.Zoom.point, Fr.fil_act, Orbit.ray, smul_zero, d_zero, e]
    rfl
  · intro y hy
    rw [← Fr.fil_atY]
    have hp := og.pos y hy
    rw [h.toLogs.atY_atY, Fr.fil_atY, fil, shift, pencil_imVec] at hp ⊢
    exact hD.push_exp (o.skew_lin _) (h.entrywiseConj_lin _) _ hp

end PolarizedNilpotentOrbit

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
