module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.EichlerFourier
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash

/-!
# Transport of Eichler classes

The last analytic input is automatic continuity on the rational boundary.
Contraction gives uniform bounds by induction on the denominator, then
decay of oscillation as one approaches any real argument. Combined with
Hecke equations this gives transport in weights greater than two.
The weight two case uses ordinary period transport from the modular curve.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup Filter
open scoped Topology MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler

open MixedTate MixedTate.Modular

/-- Assembly interface for Eichler classes of arbitrary weight. -/
def TransportAll : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) {n : ℕ} (f : Weight.Newform n),
    Transport σ n (Gamma1 f.level) f (f.gal σ) (f.gal σ).bar

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
end
end

noncomputable section

open CongruenceSubgroup Filter
open scoped Topology MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
open MixedTate MixedTate.Modular

section Automatic

variable {ι : Type*} [Finite ι] (F : ι → ℚ → ℂ) {n : ℕ} (hn : 0 < n)
    (T : ∀ i (m : ℤ), ∃ j, ∀ x : ℚ, F i (x+m) = F j x)
    (S : ∀ i, ∃ j, ∃ P : ℝ → ℂ, Continuous P ∧ ∀ x : ℚ,
      F i x = (x:ℂ)^n * F j (-x⁻¹) + P x)

include hn T S

omit T S in
lemma half_step {x : ℝ} (hx : |x| ≤ 1/2) : ‖(x:ℂ)^n‖ ≤ 1/2 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (pow_le_of_le_one (abs_nonneg _) (by linarith) hn.ne').trans hx

lemma automatic_bound : ∃ C > 0, ∀ i x, ‖F i x‖ ≤ C := by
  choose j P hP hp using S
  choose b hb using fun i => isCompact_Icc (a := (-1/2:ℝ)) (b := 1/2)
    |>.exists_bound_of_continuousOn (hP i).continuousOn
  obtain ⟨c,hc⟩ := (Set.finite_range b).bddAbove
  let B := max 1 c
  have hb0 : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨2*B, by positivity, fun i x => ?_⟩
  induction hx : x.den using Nat.strong_induction_on generalizing i x with
  | h d ih =>
    let y := x - round x
    have ay : |(y:ℝ)| ≤ 1/2 := by
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        ((Rat.cast_le (K := ℝ)).mpr (abs_sub_round x))
    obtain ⟨k,hk⟩ := T i (round x)
    rw [show x = y + round x from (sub_add_cancel _ _).symm, hk, hp]
    apply (norm_add_le _ _).trans
    have Py : ‖P k y‖ ≤ B := calc
      _ ≤ b k := hb k _ (by rw [neg_div]; exact abs_le.mp ay)
      _ ≤ c := hc ⟨k,rfl⟩
      _ ≤ B := le_max_right _ _
    by_cases hy : y = 0
    · rw [hy, Rat.cast_zero, zero_pow hn.ne', zero_mul, norm_zero, zero_add]
      rw [hy] at Py
      linarith
    have smaller : (-y⁻¹).den < d := by
      have yp : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
      rw [Rat.neg_den, Rat.den_inv, ite_eq_right (by simpa using hy),
        ← show y.den = d from (x.sub_intCast_den _).trans hx]
      have : |(y:ℝ)| < 1 := by linarith
      rw [Rat.cast_def, abs_div, abs_of_pos yp, div_lt_one yp] at this
      have e : (y.num.natAbs:ℝ) < y.den := by simpa using this
      exact_mod_cast e
    have s : ‖(y:ℂ)^n‖ ≤ 1/2 := by simpa using half_step hn ay
    rw [norm_mul]
    grw [s, ih _ smaller (j k) _ rfl, Py]
    linarith

public lemma automatic (i) : ∃ H : ℝ → ℂ, Continuous H ∧ ∀ x : ℚ, F i x = H x := by
  obtain ⟨C,hC,bC⟩ := automatic_bound F hn T S
  let l (x : ℝ) := comap (Rat.cast : ℚ → ℝ) (𝓝 x)
  let err (k : ℕ) := C * (3/4:ℝ)^k
  have approx (k : ℕ) (i : ι) (x : ℝ) : ∃ z : ℂ, ∀ᶠ r in l x, ‖F i r - z‖ ≤ err k := by
    induction k generalizing i x with
    | zero => exact ⟨0, .of_forall fun r => by simpa [err] using bC i r⟩
    | succ k ih =>
      let m := round x
      let y := x-m
      let q (r : ℚ) := r-m
      have tend : Tendsto (fun r => (q r:ℝ)) (l x) (𝓝 y) := by
        simp only [q, Rat.cast_sub, Rat.cast_intCast]
        exact tendsto_comap.sub tendsto_const_nhds
      obtain ⟨j,hj⟩ := T i m
      obtain ⟨j',P,hP,hp⟩ := S j
      have ep : 0 < err k := by unfold err; positivity
      obtain ⟨z,D,hD,hz⟩ : ∃ z : ℂ, ∃ D : ℝ, ‖(y:ℂ)^n‖ * D < err (k+1) ∧
          ∀ᶠ r in l x, ‖F j' (-(q r)⁻¹) - z‖ ≤ D := by
        have step : err (k+1) = err k * (3/4) := by simp [err, pow_succ, mul_assoc]
        by_cases h : y = 0
        · exact ⟨0, C, by rw [step, h]; simp [zero_pow hn.ne', ep],
            .of_forall fun r => by rw [sub_zero]; exact bC _ _⟩
        obtain ⟨z,hz⟩ := ih j' (-y⁻¹)
        have tend' : Tendsto (fun r => -(q r)⁻¹) (l x) (l (-y⁻¹)) :=
          tendsto_comap_iff.mpr (by
            simp only [Function.comp_def, Rat.cast_neg, Rat.cast_inv]
            exact (tend.inv₀ h).neg)
        refine ⟨z, err k, ?_, tend'.eventually hz⟩
        rw [step]
        have ny : ‖(y:ℂ)^n‖ ≤ 1/2 := half_step hn (abs_sub_round x)
        nlinarith
      let A (t : ℝ) := (t:ℂ)^n * z + P t
      let M (t : ℝ) := ‖(t:ℂ)^n‖ * D + ‖A t - A y‖
      have hc : Continuous M := by unfold M A; fun_prop
      have hy : M y < err (k+1) := by simpa [M] using hD
      refine ⟨A y, ?_⟩
      filter_upwards [hz, tend.eventually (hc.continuousAt.eventually_lt_const hy)] with r hr hm
      exact (norm_sub_le_norm_sub_add_norm_sub _ (A (q r)) _).trans <|
        le_trans (add_le_add_left (by
          have e : F i r - A (q r) = ((q r:ℝ):ℂ)^n * (F j' (-(q r)⁻¹) - z) := by
            nth_rw 1 [show r = q r + m from (sub_add_cancel _ _).symm]
            rw [hj, hp]
            unfold A
            push_cast; ring
          rw [e, norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)) _) hm.le
  have di := Rat.isDenseEmbedding_coe_real.isDenseInducing
  have lim (x : ℝ) : ∃ z, Tendsto (F i) (l x) (𝓝 z) := by
    apply CompleteSpace.complete
    refine Metric.cauchy_iff.mpr ⟨(di.comap_nhds_neBot x).map _, fun ε hε => ?_⟩
    have terr : Tendsto err atTop (𝓝 0) := by
      simpa [err] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul C
    obtain ⟨k,hk⟩ := (terr.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨z,hz⟩ := approx k i x
    exact ⟨{w | ‖w-z‖ ≤ err k}, hz, fun a (ha : ‖a-z‖ ≤ _) b (hb : ‖b-z‖ ≤ _) => by
      rw [← dist_eq_norm] at ha hb
      linarith [dist_triangle_right a b z]⟩
  refine ⟨di.extend (F i), di.continuous_extend lim, fun x => ?_⟩
  obtain ⟨z,hz⟩ := lim x
  rw [di.extend_eq_of_tendsto hz]
  exact tendsto_nhds_unique tendsto_const_nhds
    (hz.comp (show Tendsto (fun _ : Unit => x) (𝓝 ()) (l x)
      from tendsto_comap_iff.mpr tendsto_const_nhds))

end Automatic

open ModularGroup ModularForm
open UpperHalfPlane hiding I
open Complex MeasureTheory

variable {n N : ℕ} [NeZero N]

lemma edge_shift {f g : ℍ → ℂ} (m : ℤ) (h : f ∣[(n:ℤ)+2] (T ^ m) = g) (x : ℚ) :
    edge n f ((x+m:ℚ):ℂ) = edge n g x := by
  unfold edge
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  unfold kernel
  have hz : 0 < ((x:ℂ) + t * I).im := by simpa using ht
  have hz' : 0 < (((x+m:ℚ):ℂ) + t * I).im := by simpa using ht
  let z : ℍ := ⟨_, hz⟩
  let w : ℍ := ⟨_, hz'⟩
  have d : denom (T ^ m : SL(2, ℤ)) z = 1 := by
    simp [denom, coe_T_zpow, -map_zpow]
  have e : T ^ m • z = w := by
    apply UpperHalfPlane.ext
    change ((↑(T ^ m : SL(2, ℤ)) : GL (Fin 2) ℝ) • z : ℍ) = (w : ℂ)
    rw [coe_smul_of_det_pos (by simp [-map_zpow]), d, div_one]
    simp [num, coe_T_zpow, z, w, -map_zpow]
    ring
  rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz', ← h, SL_slash_apply,
    d, e, one_zpow, mul_one]

lemma edge_automatically_continuous (hn : 0 < n) (σ : Gal(ℂ/ℚ))
    (f : CuspForm Γ(N) ((n:ℤ)+2)) :
    ∃ H : ℝ → ℂ, Continuous H ∧ ∀ x : ℚ, σ (edge n f x) = H x := by
  let idx (γ : SL(2, ℤ)) : Set.range (red N) := ⟨red N γ, γ, rfl⟩
  choose rep hrep using fun i : Set.range (red N) => i.property
  let g (i : Set.range (red N)) := slashSL (rep i) f
  have ge (γ : SL(2, ℤ)) : (f : ℍ → ℂ) ∣[(n:ℤ)+2] γ = ⇑(g (idx γ)) :=
    (invAt f).congr_red (hrep (idx γ)).symm
  have step (i : Set.range (red N)) (γ : SL(2, ℤ)) :
      ∃ j, (g i : ℍ → ℂ) ∣[(n:ℤ)+2] γ = ⇑(g j) :=
    ⟨idx (rep i * γ), by rw [← ge, SlashAction.slash_mul]; rfl⟩
  rw [show ⇑f = ⇑(g (idx 1)) by rw [← ge, SlashAction.slash_one]]
  apply automatic (fun i x => σ (edge n (g i) x)) hn
  · intro i m
    obtain ⟨j,e⟩ := step i (T ^ m)
    exact ⟨j, fun x => congrArg σ (edge_shift m e x)⟩
  · intro i
    obtain ⟨j,e⟩ := step i (-S)
    let P := cross (n := n) (g i) (g j) (-S)
    refine ⟨j, fun t => eval (slope t) (σ ∘ P),
      (continuous_eval_slope _).comp continuous_ofReal, fun x => ?_⟩
    have c : ratCoeff (-S) x 0 = x := by simp [ratCoeff, coe_S]
    have m : ratMob (-S) x = -x⁻¹ := by
      rw [ratMob, c]
      simp [ratCoeff, coe_S, neg_div]
    beta_reduce
    rw [edge_transform (g i) hn (g j) (-S) e, ofReal_ratCast, eval_rat_map, m, c,
      map_add, map_mul, map_pow, map_ratCast]

open Weight

lemma newform_expansion (hn : 0 < n) (f : Weight.Newform n) :
    Expansion n f.form f.a (fun p => f.eps p) :=
  ⟨⟨hn, f.a_zero, f.hasSum⟩, f.a_one, fun _ k hp => f.prime_coeff hp k⟩

lemma gal_eps_nat [Theory] (σ : Gal(ℂ/ℚ)) (f : Weight.Newform n) (p : ℕ) :
    (f.gal σ).eps p = σ (f.eps p) := by
  simpa using Theory.gal_eps σ f p

lemma at_expansion (hn : 0 < n) (g : Weight.Newform n) {L : ℕ} (hL : g.level = L)
    (a ε : ℕ → ℂ) (ha : ∀ k, g.a k = a k) (he : ∀ p : ℕ, g.eps p = ε p) :
    ∃ f : Weight.Forms n L, ⇑f = ⇑g ∧ Expansion n f a ε := by
  subst L
  rw [← funext ha, ← funext he]
  exact ⟨g.form, rfl, newform_expansion hn g⟩

lemma positive_transport [Theory] (hn : 0 < n) (f : Weight.Newform n) (σ : Gal(ℂ/ℚ)) :
    Transport σ n (Gamma1 f.level) f (f.gal σ) (f.gal σ).bar := by
  let ε : ℕ → ℂ := fun p => f.eps p
  obtain ⟨g, eg, hg⟩ := at_expansion hn (f.gal σ) (Theory.gal_level σ f)
    (σ ∘ f.a) (σ ∘ ε) (Theory.gal_a σ f) (gal_eps_nat σ f)
  obtain ⟨h, eh, hh⟩ := at_expansion hn (f.gal σ).bar
    ((f.gal σ).bar_level.trans (Theory.gal_level σ f))
    (conj ∘ σ ∘ f.a) (conj ∘ σ ∘ ε)
    (fun k => by rw [(f.gal σ).bar_a, Theory.gal_a]; rfl)
    (fun p => (gal_eps_nat Modular.Newform.conjQ (f.gal σ) p).trans
      (congrArg conj (gal_eps_nat σ f p)))
  rw [← eh, ← eg]
  exact transport_of_continuous (Γ := Gamma1 f.level) (fun γ hγ => ⟨γ,hγ,rfl⟩) σ f.form g h
    (newform_expansion hn f) hg hh
    (edge_automatically_continuous hn σ (atGamma f.form))

section Zero

open scoped Real

lemma period_coc [EichlerTheory] (f : Weight.Newform 0) (γ : SL(2, ℤ)) (b : Index 0) :
    (two f).period γ = (2 * π * I) * coc f γ b := by
  let τ := 2 * π * I
  have e := upper_const (fun z => (two f).eichler z - τ * prim f b z)
      (fun z => by
        have d : HasDerivAt (prim f b) (f z) z := by
          simpa [weight] using! prim_deriv f.form b z
        simpa only [τ, show ⇑(two f) = ⇑f by rfl, sub_self] using!
          (EichlerTheory.deriv (two f) z).sub (d.const_mul τ))
      (γ • UpperHalfPlane.I) UpperHalfPlane.I
  rw [Modular.Newform.period, coc, Fintype.sum_eq_single b]
  · simp only [τ, coe_I] at e
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_sub, coe_I]
    linear_combination e
  · intro i h; exact (h (Subsingleton.elim _ _)).elim

lemma zero_transport [Theory] [EichlerTheory] (h : PeriodsGal)
    (f : Weight.Newform 0) (σ : Gal(ℂ/ℚ)) :
    Transport σ 0 (Gamma1 f.level) f (f.gal σ) (f.gal σ).bar := by
  obtain ⟨x,y,e⟩ := h σ (two f)
  rw [gal_two, bar_two] at e
  let τ := 2 * π * I
  have nz : σ τ ≠ 0 := (map_ne_zero _).mpr (by simp [τ, Real.pi_ne_zero])
  refine ⟨x * τ / σ τ, y * conj τ / σ τ, fun γ hγ b => ?_⟩
  apply mul_left_cancel₀ nz
  rw [← map_mul, ← period_coc, e γ hγ, period_coc _ _ b, period_coc _ _ b, map_mul]
  dsimp only [τ] at *
  field_simp

end Zero

public theorem TransportAll.assemblyStep [Theory] [EichlerTheory] (h : PeriodsGal) :
    TransportAll := by
  intro σ n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun f => zero_transport h f σ
  exact fun f => positive_transport hn f σ

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
