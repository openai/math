module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixer

/-!
# Averaging and side conditions for the mixed inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


variable {U V : TimeGroup L.G → ℝ}

private def lag (U V : TimeGroup L.G → ℝ) (t : ℝ) (μ : Pair L) : ℝ :=
  ∫ x : ℝ, ∫ p, U (ofAdd x,p.1) * V (ofAdd (x+t),p.2) ∂μ

private lemma bump_rich (hu lu hv lv) (t) (μ) :
    bump μ t (rich U hu lu) (rich V hv lv) = lag U V t μ := by
  simp [bump,rich,lag,← integral_complex_ofReal]

variable {Λ : Quarters → Pair L}

/-- All integrals in `fore` defined; summand supported on finitely many indices
(even without omissions or weight). -/
lemma fore_side (hu : IsSignal U) (lu : Reads L.label U)
    (hv : IsSignal V) (lv : Reads L.label V) (h : ∀ q, Coupled (Λ q)) :
    Integrable (fun z => U z * Real.exp (-z.1.toAdd / 2)) (kappa L.G) ∧
    Integrable (fun z => V z * Real.exp (z.1.toAdd / 2)) (kappa L.G) ∧
    let g (q : Quarters) (x : ℝ) (ab : L.G × L.G) :=
      U (ofAdd x, ab.1) * V (ofAdd (x + primeTime q), ab.2)
    (∀ q, Integrable (uncurry (g q)) (volume.prod (Λ q)) ∧
      (∀ x, Integrable (g q x) (Λ q)) ∧ Integrable (fun x => ∫ p, g q x p ∂Λ q)) ∧
    (support (fun q => ∫ x, ∫ p, g q x p ∂Λ q)).Finite := by
  refine ⟨(hu.mul_continuous (by fun_prop)).integrable,
    (hv.mul_continuous (by fun_prop)).integrable, ?_⟩
  intro g
  constructor
  · intro q
    have := (h q).prob
    have hg : IsSignal (uncurry (g q)) := by
      simpa [Function.comp_def,g,rich] using! (bump_signal (primeTime q)
        (rich U hu lu) (rich V hv lv)).map Complex.continuous_re rfl
    exact ⟨hg.integrable, fun x => (line (turned hg) measurable_const).integrable,
      (integrate hg _).integrable⟩
  · obtain ⟨a,ha⟩ := low (rich U hu lu)
    obtain ⟨b,hb⟩ := low (rich V hv lv)
    apply (finite_primeTime_le (a+b)).subset
    intro q hq
    by_contra! hn
    change ¬primeTime q ≤ _ at hn
    have e := bump_out ha hb ((not_le.mp hn).trans_le (le_abs_self _)) (Λ q)
    rw [bump_rich,Complex.ofReal_eq_zero] at e
    exact hq e

variable {S : Set Nat.Primes}

lemma fore_congr (h : ∀ q, Coupled (Λ q)) {U' V'}
    (hu : U =ᵐ[kappa L.G] U') (hv : V =ᵐ[kappa L.G] V') :
    fore S Λ U V = fore S Λ U' V' := by
  unfold fore
  refine congrArg₂ _ (congrArg₂ _ (integral_congr_ae (hu.mul .rfl))
    (integral_congr_ae (hv.mul .rfl))) (tsum_congr fun q => ?_)
  have := (h q).prob
  have pu : MeasurePreserving (fun w : ℝ × _ => (ofAdd w.1,w.2.1))
      (volume.prod (Λ q)) (kappa L.G) :=
    (MeasurePreserving.id volume).prod ⟨measurable_fst, (h q).left⟩
  have pv : MeasurePreserving (fun w : ℝ × _ => (ofAdd (w.1+primeTime q),w.2.2))
      (volume.prod (Λ q)) (kappa L.G) :=
    (measurePreserving_add_right volume (primeTime q)).prod ⟨measurable_snd, (h q).right⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (pu.quasiMeasurePreserving.ae hu),
    Measure.ae_ae_of_ae_prod (pv.quasiMeasurePreserving.ae hv)] with x h₁ h₂
  exact integral_congr_ae (EventuallyEq.mul h₁ h₂)

variable {E : (TimeGroup L.G → ℝ) → ℝ≥0∞}

theorem Mixed.inequality_ae (h : Mixed L.label E S Λ) (he : IsEnergy E)
    {W} (hw : IsSignal W) (lw : Reads L.label W) (pw : 0 ≤ W)
    (hu : IsSignal U) (lu : Reads L.label U) (pu : 0 ≤ U)
    (hv : IsSignal V) (lv : Reads L.label V) (pv : 0 ≤ V)
    (d : ∀ᵐ z ∂kappa L.G, U z * V z = 0) :
    (E (W + U + V) : EReal) + E W ≤ E (W + U) + (E (W + V) : EReal) +
      ↑(fore S Λ U V + fore S Λ V U) := by
  let V' := {z | U z = 0}.indicator V
  have i : IsSignal V' := hv.indicator (measurableSet_eq_fun hu.measurable measurable_const)
  have p : 0 ≤ V' := fun z => indicator_nonneg (fun x _ => pv x) z
  have l : Reads L.label V' := by intro x a b hab; simp [V',indicator,lu x a b hab,lv x a b hab]
  have k : ∀ z, U z * V' z = 0 := by intro z; by_cases t : U z = 0 <;> simp [V', t]
  have eq : V' =ᵐ[kappa L.G] V := by
    filter_upwards [d] with z hz
    rcases mul_eq_zero.mp hz with e|e <;> simp [V',indicator,e]
  have je q : Coupled (Λ q) := ⟨h.left q,h.right q⟩
  have ineq := h.inequality hw lw pw hu lu pu i l p k
  have sub {X} (hx : IsSignal X) (px : 0 ≤ X) : E (X + V') = E (X + V) :=
    he.congr_ae (hx.add i) (add_nonneg px p) (hx.add hv) (add_nonneg px pv) (.add .rfl eq)
  rw [sub hw pw, sub (hw.add hu) (add_nonneg pw pu), fore_congr je eq .rfl, fore_congr je .rfl eq]
    at ineq
  exact ineq

private lemma lap_rich (hu lu hv lv) :
    lapPair (1/2) (rich U hu lu) (rich V hv lv) =
      ↑((∫ z, U z * Real.exp (-z.1.toAdd / 2) ∂kappa L.G) *
        (∫ z, V z * Real.exp (z.1.toAdd / 2) ∂kappa L.G)) := by
  have pole W hw lw (c : ℝ) :
      mean (twist c (rich (L:=L) W hw lw)) =
        ↑(∫ z, W z * Real.exp (c*z.1.toAdd) ∂kappa L.G) := by
    change (∫ z, twist c _ z ∂kappa L.G) = _
    simp [← integral_complex_ofReal,rich,twist_apply,mul_comm]
  rw [lapPair, ← Complex.ofReal_neg, pole, pole, Complex.conj_ofReal]
  simp only [neg_mul, one_div_mul_eq_div, neg_div, Complex.ofReal_mul]

private def row (s : Oxide L) (U V) (q : Quarters) :=
  s.Sᶜ.indicator (fun _ => primeWeight q) q.1 * lag U V (primeTime q) (drift (s.Λ q))

private lemma rows (s : Oxide L) (hu : IsSignal U) (lu : Reads L.label U)
    (hv : IsSignal V) (lv : Reads L.label V) : Summable (row s U V) := by
  apply summable_of_hasFiniteSupport
  apply (fore_side hu lu hv lv (fun q => (s.joint q).drifted)).2.2.2.subset
  exact fun q h e => h (show _ * lag .. = 0 from mul_eq_zero_of_right _ e)

private lemma cross_rich (s : Oxide L) (hu lu hv lv) :
    s.cross (rich U hu lu) (rich V hv lv) =
      ↑(fore s.S (drift ∘ s.Λ) U V + fore s.S (drift ∘ s.Λ) V U) := by
  unfold Oxide.cross fore
  rw [lap_rich,lap_rich,Complex.conj_ofReal,sub_add_sub_comm,Complex.ofReal_sub,Complex.ofReal_add]
  congr 1
  change _ = Complex.ofReal ((∑' q, row s U V q) + ∑' q, row s V U q)
  rw [((rows s hu lu hv lv).tsum_add (rows s hv lv hu lu)).symm,
    Complex.ofReal_tsum]
  apply tsum_congr
  intro q
  by_cases h : q.1 ∈ s.S <;> simp [row,Oxide.needle,h,bump_rich,mul_add]

theorem Mixed.average (h : Mixed L.label E S Λ) (he : IsEnergy E) (hS : S.Finite) :
    Mixed L.label E S (fun q => drift (Λ q)) := by
  let s : Oxide L := ⟨E,S,Λ,he,hS,h⟩
  refine ⟨fun q => (s.joint q).drifted.left, fun q => (s.joint q).drifted.right, ?_⟩
  intro W U V hw lw pw hu lu pu hv lv pv d
  have sep : Apart (rich U hu lu) (rich V hv lv) :=
    fun z => by simp [rich,← Complex.ofReal_mul,d]
  have a := s.mix (sunny_rich hw lw pw) (sunny_rich hu lu pu) (sunny_rich hv lv pv) sep
  rw [cross_rich,Complex.ofReal_re] at a
  simp only [Oxide.price,map_add] at a
  exact a

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
