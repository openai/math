module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateLambert
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateSpec
import OAI.NumberTheory.Transcendence.Geo.Proj.Sample

/-!
## Constructing the Tate test

We evaluate regular functions at the cusp as rational Laurent series satisfying
the denominator-prime condition. By affineness this gives a point, subsequently
base changed to the cube. We establish all parts of the test depending only on
this base point, and construct the elliptic points using the cubic.

The subtle patching condition is the exact equality of the two faces after
multiplication by the level. This follows from period relations after passing
to a ring interpolating between the cube and analytic arcs. See `Track` and
`TestPoint.faces`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate

open LaurentSeries HahnSeries Filter Topology UpperHalfPlane
open AlgebraicGeometry CategoryTheory MixedTate.Elliptic ModularForm CongruenceSubgroup

local notation "ω" => tatePeriod
local notation "q₁" => Function.Periodic.qParam 1

variable {n M : ℕ}


/-! ### The parameter and inverse near the cusp -/

def liftQ (z : ℂ) : ℍ :=
  ofComplex (Function.Periodic.invQParam 1 z)

local notation "IInf" => comap Complex.im atTop

lemma tendsto_liftQ : Tendsto liftQ (𝓝[≠] 0) atImInfty :=
  tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto zero_lt_one)

lemma high_im (t : ℝ) : ∀ᶠ z in IInf, t < z.im :=
  (tendsto_comap : Tendsto Complex.im IInf atTop).eventually (eventually_gt_atTop t)

lemma high_coe : ∀ᶠ z in IInf, (ofComplex z : ℂ) = z := by
  filter_upwards [high_im 0] with z hz
  exact congrArg UpperHalfPlane.coe (ofComplex_apply ⟨z, hz⟩)

lemma q_liftQ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q₁ (liftQ z) = z := by
  filter_upwards [(Function.Periodic.invQParam_tendsto zero_lt_one).eventually high_coe,
      self_mem_nhdsWithin] with z hz hn
  rw [liftQ, hz]
  exact Function.Periodic.qParam_right_inv one_ne_zero hn

lemma q_eq (z : ℂ) : q₁ z = Complex.exp (ω * z) := by
  simp [Function.Periodic.qParam, tatePeriod]

lemma hasDeriv_q (z : ℂ) : HasDerivAt q₁ (q₁ z * ω) z := by
  rw [funext q_eq]
  simpa using ((hasDerivAt_id' z).const_mul ω).cexp

lemma lift_deriv {F : ℍ → ℂ} {g : ℂ → ℂ}
    (h : ∀ᶠ z in atImInfty, F z = g (q₁ z))
    (hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g z) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      z * deriv g z = deriv (F ∘ ofComplex) (liftQ z) / ω := by
  have e : F ∘ ofComplex =ᶠ[IInf] g ∘ q₁ := by
    filter_upwards [tendsto_comap_im_ofComplex.eventually h, high_coe] with z hz hc
    exact hz.trans (by rw [hc]; rfl)
  obtain ⟨s, hs, sub⟩ := mem_comap.mp e
  obtain ⟨t, ht⟩ := mem_atTop_sets.mp hs
  filter_upwards [hd, q_liftQ, (tendsto_coe_atImInfty.comp tendsto_liftQ).eventually (high_im t)]
      with z hz he hi
  change t < (liftQ z : ℂ).im at hi
  have ee : F ∘ ofComplex =ᶠ[𝓝 (liftQ z : ℂ)] g ∘ q₁ := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hi)]
      with w hw using sub (ht _ hw.le)
  have hw : DifferentiableAt ℂ g (q₁ (liftQ z)) := by rwa [he]
  rw [ee.deriv_eq, (hw.hasDerivAt.comp _ (hasDeriv_q _)).deriv, he,
    eq_div_iff tatePeriod_ne_zero]
  ring


/-! ### Rationality and denominator condition -/

lemma goodTaylor_series {f : ℂ → ℂ} (hf : GoodTaylor f) :
    ∃ r, AtZero (complexSeries r) f := by
  obtain ⟨ha, d, _, hd⟩ := hf
  let s : ℂ⸨X⸩ := taylorSeries 0 f
  have cs (O : Subring ℚ) (ho : (d : ℚ)⁻¹ ∈ O) (i : ℤ) :
      s.coeff i ∈ O.map (algebraMap ℚ ℂ) := by
    rcases lt_or_ge i 0 with hi|hi
    · rw [(hasOrder_coe _).coeff_eq_zero hi]
      exact zero_mem _
    lift i to ℕ using hi
    rw [coeff_coe_powerSeries, coeff_taylorSeries]
    have had (x : ℂ) (hx : x ∈ Algebra.adjoin ℤ {(d : ℂ)⁻¹}) :
        x ∈ O.map (algebraMap ℚ ℂ) := by
      induction hx using Algebra.adjoin_induction with
      | mem _ h =>
        obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨_, ho, by rw [map_inv₀, map_natCast]⟩
      | algebraMap z => exact intCast_mem _ z
      | add _ _ _ _ h h' => exact add_mem h h'
      | mul _ _ _ _ h h' => exact mul_mem h h'
    exact had _ (hd i)
  obtain ⟨x, _, e⟩ := (hasOrder_order s).exists_mapHom (f := algebraMap ℚ ℂ) (fun i => by
    obtain ⟨z, _, hz⟩ := cs ⊤ trivial i
    exact ⟨z, hz⟩)

  have hx : x ∈ Base := by
    apply mem_Base.mpr
    filter_upwards [eventually_localRat (d : ℚ)⁻¹] with p hp i
    obtain ⟨z, hz, he⟩ := cs _ hp i
    rw [← e, coeff_mapHom] at he
    rwa [← (algebraMap ℚ ℂ).injective he]
  refine ⟨⟨x, hx⟩, ?_⟩
  change AtZero (mapHom (algebraMap ℚ ℂ) x) f
  rw [e]
  exact .taylor ha

lemma realizer {F : ℍ → ℂ} {d : ℕ} {f : ℂ → ℂ} (hf : GoodTaylor f)
    (h : ∀ᶠ z in atImInfty, F z * q₁ z ^ d = f (q₁ z)) :
    ∃ r, AtZero (complexSeries r) (F ∘ liftQ) ∧
      AtZero (single 1 1 * LaurentSeries.derivative ℂ (complexSeries r))
        (fun z => deriv (F ∘ ofComplex) (liftQ z) / ω) := by
  obtain ⟨s, hs⟩ := goodTaylor_series hf
  let r₀ : BaseField := ⟨_, single_mem_Base (-(d : ℤ)) 1⟩
  let g (z : ℂ) := f z * (1 * z ^ (-(d : ℤ)))
  have hg : AtZero (complexSeries (s * r₀)) g := by
    have e : complexSeries r₀ = single (-(d : ℤ)) 1 := by
      change mapHom _ (single _ 1) = _
      rw [mapHom_single, map_one]
    rw [map_mul, e]
    exact hs.mul (.single _ _)

  have he : ∀ᶠ z in atImInfty, F z = g (q₁ z) := by
    filter_upwards [h] with z hz
    unfold g
    rw [← hz, one_mul, zpow_neg, zpow_natCast, mul_inv_cancel_right₀]
    exact pow_ne_zero _ (by rw [q_eq]; exact Complex.exp_ne_zero _)
  refine ⟨_, hg.congr ?_, ((AtZero.single 1 1).mul hg.derivative).congr ?_⟩
  · filter_upwards [tendsto_liftQ.eventually he, q_liftQ] with z hz hz'
    rw [hz'] at hz
    exact hz.symm
  · have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g z := by
      obtain ⟨r, hr, hg⟩ := hg.exists_represents
      filter_upwards [punctured_mem hr] with z hz using
        (hg.analyticOnNhd z hz).differentiableAt
    filter_upwards [lift_deriv he hd] with z hz
    simp [hz]


/-! ### Point over the constant field -/

variable (S : KSModel M)

def valAt (r : S.Y.X.Raw) (z : ℍ) : ℂ := (S.u z).val.eval r

def derivAt (r : S.Y.X.Raw) (z : ℍ) : ℂ :=
  deriv (valAt S r ∘ ofComplex) z

lemma valAt_series (r) (hr : S.Y.X.RegOn Set.univ r) :
    ∃ t, AtZero (complexSeries t) (valAt S r ∘ liftQ) ∧
      AtZero (single 1 1 * LaurentSeries.derivative ℂ (complexSeries t))
        (fun z => derivAt S r (liftQ z) / ω) := by
  obtain ⟨d, f, hf, h⟩ := S.qexp r hr
  exact realizer (F := valAt S r) hf h

structure BasePoint where
  y0 : S.Y.X.pt BaseField
  s0 : BaseField
  yexp (r) (hr : S.Y.X.RegOn Set.univ r) :
    AtZero (complexSeries (y0.ev r)) (valAt S r ∘ liftQ)
  sexp : AtZero (complexSeries s0) (S.s ∘ liftQ)

lemma exists_basePoint : Nonempty (BasePoint S) := by
  let ev (z : ℂ) : S.Y.X.regOnSubring Set.univ →+* ℂ :=
    (S.u (liftQ z)).val.eval.comp (S.Y.X.regOnSubring Set.univ).subtype
  have all (r) : ∃ t, AtZero (complexSeries t) (fun z => ev z r) := by
    obtain ⟨t, ht, _⟩ := valAt_series S r.val r.prop
    exact ⟨t, ht⟩
  choose t ht using all

  let hom : S.Y.X.regOnSubring Set.univ →+* BaseField := {
    toFun := t
    map_zero' := by
      refine complexSeries.injective ((ht 0).unique ?_)
      rw [map_zero]
      simp only [map_zero]
      exact AtZero.zero
    map_one' := by
      refine complexSeries.injective ((ht 1).unique ?_)
      simp only [map_one]
      exact AtZero.one
    map_add' r s := by
      refine complexSeries.injective ((ht (r+s)).unique ?_)
      simp only [map_add]
      exact (ht r).add (ht s)
    map_mul' r s := by
      refine complexSeries.injective ((ht (r*s)).unique ?_)
      simp only [map_mul]
      exact (ht r).mul (ht s)
  }
  obtain ⟨y, hy⟩ := Scheme.pt.evGlobal_bijective.2 hom
  obtain ⟨f, hf, _, h⟩ := S.qexp_s
  obtain ⟨s, hs⟩ := goodTaylor_series hf
  refine ⟨⟨y, s, fun r hr => ?_, hs.congr ?_⟩⟩
  · change AtZero (complexSeries (y.evGlobal ⟨r, hr⟩)) _
    rw [hy]
    exact ht ⟨r, hr⟩
  · filter_upwards [tendsto_liftQ.eventually h, q_liftQ] with z hz hz'
    rw [hz'] at hz
    exact hz.symm


namespace BasePoint

variable {S} (P : BasePoint S)

lemma s0_ne : P.s0 ≠ 0 := by
  intro h
  have e := P.sexp
  rw [h, map_zero] at e
  obtain ⟨z, hz⟩ := (e.eventuallyEq .zero).exists
  exact S.ne_s _ hz

def y (n) : S.Y.X.pt (TopRing n) :=
  P.y0.map (base _)

def s (n) : TopRing n :=
  base _ P.s0

def sInv (n) : TopRing n :=
  base _ (P.s0⁻¹)

lemma s_mul_sInv : P.s n * P.sInv n = 1 := by
  rw [s, sInv, ← map_mul, mul_inv_cancel₀ P.s0_ne, map_one]

lemma sInv_unit : IsUnit (P.sInv n) :=
  isUnit_iff_exists_inv.mpr ⟨P.s n, by rw [mul_comm, s_mul_sInv]⟩

lemma s_expands (w : Chart n) : Expands w (P.s n) (S.s ∘ liftQ) := by
  rw [Expands, s, sp_base]
  exact P.sexp

lemma sInv_expands (w : Chart n) :
    Expands w (P.sInv n) (fun z => (S.s (liftQ z))⁻¹) :=
  (P.s_expands w).inverse P.s_mul_sInv

lemma y_face {a} (f g : Vertex.full n ⟶ a) :
    (P.y n).map (face f) = (P.y n).map (face g) := by
  rw [y, Scheme.pt.map_map, Scheme.pt.map_map]
  apply congrArg (fun h : BaseField →+* RingAt a => P.y0.map h)
  exact RingHom.ext fun r => (face_base f r).trans (face_base g r).symm

lemma y_ev (r) (hr : S.Y.X.RegOn Set.univ r) :
    (P.y n).ev r = base _ (P.y0.ev r) :=
  P.y0.ev_map _ (hr.mono (Set.subset_univ _))

lemma y_Dtor (r) (hr : S.Y.X.RegOn Set.univ r) (j) :
    D (some j) ((P.y n).ev r) = 0 := by
  rw [y_ev P r hr, D_tor_base]

lemma y_expands (w : Chart n) (r) (hr : S.Y.X.RegOn Set.univ r) :
    Expands w ((P.y n).ev r) (valAt S r ∘ liftQ) := by
  rw [y_ev P r hr, Expands, sp_base]
  exact P.yexp r hr

lemma y_Dbase (r) (hr : S.Y.X.RegOn Set.univ r) :
    Expands (origin _) (D none ((P.y n).ev r))
      (fun z => derivAt S r (liftQ z) / ω) := by
  obtain ⟨t, ht, hd⟩ := valAt_series S r hr
  rw [y_ev P r hr, Expands, sp_D, sp_base, (P.yexp r hr).unique ht]
  exact hd
private lemma beta_cancel {c a b da db s : ℂ} (hs : s ≠ 0)
    (h : c * (2 * a * db - 3 * b * da) / (a^3 - 27 * b^2) = ω * s^2) :
    c * (2 * a * (db / ω) - 3 * b * (da / ω)) =
      (a^3 - 27 * b^2) * s^2 := by
  have hn : a^3 - 27 * b^2 ≠ 0 := by
    intro hz
    rw [hz, div_zero] at h
    exact mul_ne_zero tatePeriod_ne_zero (pow_ne_zero _ hs) h.symm
  rw [← mul_div_assoc, ← mul_div_assoc (3*b), ← sub_div, ← mul_div_assoc,
    div_eq_iff tatePeriod_ne_zero, (div_eq_iff hn).mp h]
  ring

lemma beta :
    let a := (P.y n).ev S.p
    let b := (P.y n).ev S.q
    algebraMap ℚ _ (3 / (2 * M)) * (2 * a * D none b - 3 * b * D none a) =
      (a ^ 3 - 27 * b ^ 2) * P.s n ^ 2 := by
  have ha := P.y_expands (origin (Vertex.full n)) _ S.reg_p
  have hb := P.y_expands (origin (Vertex.full n)) _ S.reg_q
  refine Expands.unique (((Expands.rational _).mul
    (((Expands.two.mul ha).mul (P.y_Dbase _ S.reg_q)).sub
      ((Expands.three.mul hb).mul (P.y_Dbase _ S.reg_p)))).congr ?_)
    (((ha.pow _).sub (Expands.twentySeven.mul (hb.pow _))).mul ((P.s_expands _).pow _))

  refine Eventually.of_forall fun z => ?_
  push_cast
  exact beta_cancel (S.ne_s _) (S.beta _)

lemma extract (k : ℕ) (f : CuspForm (Gamma1 M) k)
    (r) (hr : S.Y.X.RegOn Set.univ r) (hu : ∀ z, valAt S r z = f z / S.s z ^ k)
    (j : ℕ) :
    (res j ((P.y n).ev r * P.s n ^ k) : ℂ) = (qExpansion 1 f).coeff j := by
  have : NeZero M := ⟨by have := S.hM; omega⟩
  have hex := (P.y_expands (origin (Vertex.full n)) r hr).mul ((P.s_expands _).pow k)
  rw [Expands, P.y_ev r hr, s, ← map_pow, ← map_mul, sp_base] at hex
  have eq : complexSeries (P.y0.ev r * P.s0 ^ k) = qExpansion 1 f := by
    refine hex.unique ?_
    filter_upwards [q_liftQ] with z hz
    rw [hasSumAt_coe]
    simp only [Function.comp_apply, hu, div_mul_cancel₀ _ (pow_ne_zero _ (S.ne_s _))]
    simpa only [hz, smul_eq_mul] using
      hasSum_qExpansion one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f (by simp))
        (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) (liftQ z)
  rw [P.y_ev r hr, s, ← map_pow, ← map_mul, res_base, ← coeff_complexSeries,
    eq, coeff_coe_powerSeries]

end BasePoint

/-! ### The elliptic points: analytic arcs and the period relation -/

lemma tchar_ne (e : Exponent n) : tchar e ≠ 0 :=
  (map_ne_zero_iff _ (torusCharacter_injective n)).mpr (by simp)

def argument (w : Chart n) (i : Fin n) (z : ℂ) : ℂ :=
  Complex.log (tchar (vert i).2) / ω + (1 + digit w i : ℕ) * (liftQ z : ℂ)

lemma exp_argument (w : Chart n) (i : Fin n) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Complex.exp (ω * argument w i z) = uVal w i z := by
  filter_upwards [q_liftQ] with z hz
  rw [argument, mul_add, Complex.exp_add, mul_div_cancel₀ _ tatePeriod_ne_zero,
    Complex.exp_log (tchar_ne _), mul_left_comm ω, Complex.exp_nat_mul,
    ← q_eq, hz]
  rfl

def arc (w : Chart n) (i : Fin n) (z : ℂ) :=
  S.exp (liftQ z) (argument w i z)

lemma arc_period (w v : Chart n) (i : Fin n) (z : ℂ) :
    M • arc S w i z = M • arc S v i z := by
  unfold arc
  rw [← map_nsmul, ← map_nsmul, ← sub_eq_zero, ← map_sub, S.ker_exp]
  refine ⟨digit w i - digit v i, 0, ?_⟩
  rw [argument, argument, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring


abbrev yArc (z : ℂ) := (S.u (liftQ z)).val
def arcX (w : Chart n) (i : Fin n) (z : ℂ) := (arc S w i z).val.eval S.x
def arcY (w : Chart n) (i : Fin n) (z : ℂ) := (arc S w i z).val.eval S.y
def Valid (w : Chart n) (i : Fin n) (z : ℂ) := (arc S w i z).val.support ∈ S.aff

lemma run_arc (w : Chart n) (i : Fin n) :
    ∃ L : LambertData, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      Valid S w i z ∧
      arcX S w i z = L.X (z^M) (uVal w i z) (vVal M w i z) / S.s (liftQ z) ^ 2 ∧
      arcY S w i z = L.Y (z^M) (uVal w i z) (vVal M w i z) / S.s (liftQ z) ^ 3 := by
  obtain ⟨L, h⟩ := S.lambert
  refine ⟨L, ?_⟩
  filter_upwards [q_liftQ, exp_argument w i, uv_eq S.hM w i, (inputU w i).small,
    (inputV S.hM w i).small] with z he harg huv hu hv
  exact h (liftQ z) (argument w i z) (z^M) _ _ (by rw [he]) harg huv hu hv

lemma eventually_valid (w : Chart n) (i : Fin n) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Valid S w i z := by
  obtain ⟨_, h⟩ := run_arc S w i
  exact h.mono fun _ hz => hz.1

lemma arc_cubic (w : Chart n) (i : Fin n) (z : ℂ) (hz : Valid S w i z) :
    arcY S w i z ^ 2 =
      4 * arcX S w i z ^ 3 - valAt S S.p (liftQ z) * arcX S w i z -
      valAt S S.q (liftQ z) := by
  let e := arc S w i z
  have base_eq (r) : valAt S r (liftQ z) = e.val.eval (S.E.alg.π.rawMap r) := by
    rw [← Scheme.pt.eval_pt, e.property]
    rfl
  rw [base_eq, base_eq, arcX, arcY]
  simp only [Scheme.pt.eval_def]
  have h := congrArg e.val.evalOs (S.cubic hz)
  rw [map_pow, map_sub, map_sub, map_mul, map_mul, map_pow, map_ofNat] at h
  exact h

lemma valAt_eq (r) (hr : S.Y.X.RegOn Set.univ r) (z : ℂ) :
    valAt S r (liftQ z) = (yArc S z).ev r :=
  ((yArc S z).ev_eq_eval (hr _ trivial)).symm


/-! ### Universal plane coordinates -/

variable {A B : Type} [CommRing A] [CommRing B]

structure PlanePoint (b : S.Y.X.pt A) where
  x : A
  y : A
  cubic : y ^ 2 = 4 * x ^ 3 - b.ev S.p * x - b.ev S.q

namespace PlanePoint

variable {S} {b : S.Y.X.pt A} (p : PlanePoint S b)

def point : S.E.pt b :=
  (S.point b p.x p.y p.cubic).exists.choose

lemma spec :
    Set.range p.point.val.hom ⊆ S.aff ∧
    p.point.val.ev S.x = p.x ∧ p.point.val.ev S.y = p.y :=
  (S.point b p.x p.y p.cubic).exists.choose_spec

lemma unique (e : S.E.pt b) (ha : Set.range e.val.hom ⊆ S.aff)
    (hx : e.val.ev S.x = p.x) (hy : e.val.ev S.y = p.y) :
    e = p.point :=
  (S.point b p.x p.y p.cubic).unique ⟨ha, hx, hy⟩ p.spec

lemma natural {b' : S.Y.X.pt B} (f : A →+* B) (he : b.map f = b')
    (p' : PlanePoint S b') (hx : f p.x = p'.x) (hy : f p.y = p'.y) :
    S.E.map f he p.point = p'.point := by
  apply p'.unique
  · rw [AGp.val_map, Scheme.pt.hom_map]
    rintro _ ⟨i, rfl⟩
    exact p.spec.1 (Set.mem_range_self (Sp.map f i))
  · rw [AGp.val_map, Scheme.pt.ev_map _ _ (S.reg_x.mono p.spec.1), p.spec.2.1, hx]
  · rw [AGp.val_map, Scheme.pt.ev_map _ _ (S.reg_y.mono p.spec.1), p.spec.2.2, hy]

def map {b' : S.Y.X.pt B} (f : A →+* B) (he : b.map f = b') :
    PlanePoint S b' where
  x := f p.x
  y := f p.y
  cubic := by
    have h := congrArg f p.cubic
    rw [map_pow, map_sub, map_sub, map_mul, map_pow, map_ofNat, map_mul] at h
    rw [← he, Scheme.pt.ev_map _ _ (S.reg_p.mono (Set.subset_univ _)),
      Scheme.pt.ev_map _ _ (S.reg_q.mono (Set.subset_univ _))]
    exact h

end PlanePoint

def arcPt (w : Chart n) (i : Fin n) (z : ℂ) (hz : Valid S w i z) :
    PlanePoint S (yArc S z) where
  x := arcX S w i z
  y := arcY S w i z
  cubic := by rw [arc_cubic S w i z hz, valAt_eq S _ S.reg_p, valAt_eq S _ S.reg_q]

lemma point_arc (w : Chart n) (i : Fin n) (z : ℂ) (hz : Valid S w i z) :
    (arcPt S w i z hz).point = arc S w i z := by
  symm
  apply PlanePoint.unique
  · rintro _ ⟨k, rfl⟩
    exact ((arc S w i z).val.specializes_support k).mem_open S.aff.isOpen hz
  · exact Scheme.pt.ev_eq_eval _ (S.reg_x _ hz)
  · exact Scheme.pt.ev_eq_eval _ (S.reg_y _ hz)


/-! ### The cube point -/

variable {S}

structure TestPoint (P : BasePoint S) (i : Fin n) where
  plane : PlanePoint S (P.y n)
  unit : IsUnit plane.y
  deriv (j) : D (some j) plane.x = if i = j then P.s n * plane.y else 0
  expandsX (w : Chart n) : Expands w plane.x (arcX S w i)
  expandsY (w : Chart n) : Expands w plane.y (arcY S w i)

lemma testPoint (P : BasePoint S) (i : Fin n) : Nonempty (TestPoint P i) := by
  obtain ⟨c⟩ := coordinates S.hM i
  let x := c.X * P.sInv n ^ 2
  let y := c.Y * P.sInv n ^ 3
  have hx (w : Chart n) : Expands w x (arcX S w i) := by
    obtain ⟨L, h⟩ := run_arc S w i
    refine ((c.expX w L).mul ((P.sInv_expands w).pow _)).congr ?_
    filter_upwards [h] with z hz
    rw [hz.2.1, div_eq_mul_inv, inv_pow]
  have hy (w : Chart n) : Expands w y (arcY S w i) := by
    obtain ⟨L, h⟩ := run_arc S w i
    refine ((c.expY w L).mul ((P.sInv_expands w).pow _)).congr ?_
    filter_upwards [h] with z hz
    rw [hz.2.2, div_eq_mul_inv, inv_pow]

  have cubic : y ^ 2 = 4 * x ^ 3 - (P.y n).ev S.p * x - (P.y n).ev S.q := by
    let w := origin (Vertex.full n)
    exact Expands.unique (((hy w).pow _).congr ((eventually_valid S w i).mono (arc_cubic S w i)))
      (((Expands.four.mul ((hx w).pow _)).sub ((P.y_expands w _ S.reg_p).mul (hx w))).sub
        (P.y_expands w _ S.reg_q))
  refine ⟨⟨⟨x, y, cubic⟩, c.unit.mul (P.sInv_unit.pow _), fun j => ?_, hx, hy⟩⟩
  change D (some j) (c.X * P.sInv n ^ 2) =
    if i = j then P.s n * (c.Y * P.sInv n ^ 3) else 0
  have hs : D (some j) (P.sInv n) = 0 := D_tor_base _ _
  rw [D_mul, Derivation.leibniz_pow, hs, smul_zero, smul_zero, mul_zero, zero_add, c.deriv]
  split
  · linear_combination - c.Y * P.sInv n ^ 2 * P.s_mul_sInv (n := n)
  · rw [mul_zero]

/-! ### Transfer across jointly injective maps -/

open CategoryTheory.Limits

lemma jointly_equal {X Y : Scheme.{0}} (g : X ⟶ Y) [IsSeparated g]
    {I : Type} (φ : I → A →+* B) (joint : ∀ a b, (∀ i, φ i a = φ i b) → a = b)
    {x y : X.pt A} (hover : g.pt x = g.pt y)
    (eq : ∀ i, x.map (φ i) = y.map (φ i)) : x = y := by
  let p : (pullback g g).pt A :=
    ⟨pullback.lift x.hom y.hom (congrArg Scheme.pt.hom hover)⟩
  obtain ⟨z, hz⟩ := Scheme.Hom.exists_pt_of_jointly (pullback.diagonal g) φ joint p (fun i => by
    refine ⟨x.map (φ i), Scheme.pt.ext ?_⟩
    rw [Scheme.pt.hom_pt, Scheme.pt.hom_map, Scheme.pt.hom_map]
    change _ = _ ≫ pullback.lift _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.assoc, pullback.lift_snd]
      exact congrArg Scheme.pt.hom (eq i))
  have h : z.hom ≫ pullback.diagonal g = pullback.lift x.hom y.hom (congrArg Scheme.pt.hom hover) :=
    congrArg Scheme.pt.hom hz
  have hx : z.hom = x.hom := by simpa [pullback.lift_fst] using h =≫ pullback.fst g g
  have hy : z.hom = y.hom := by simpa [pullback.lift_snd] using h =≫ pullback.snd g g
  exact Scheme.pt.ext (hx.symm.trans hy)

/-!
### Interpolation ring

For any vertex, track its series and a complex function realizing it under
specialization at the origin chart. The projections to complex numbers are
jointly faithful. No convergence of the entire vertex ring is needed.
-/

def tracks (a : Vertex n) : Subring (RingAt a × (ℂ → ℂ)) where
  carrier := {x | Expands (origin a) x.1 x.2}
  zero_mem' := Expands.zero
  one_mem' := Expands.one
  add_mem' := Expands.add
  mul_mem' := Expands.mul
  neg_mem' {x} hx := by
    rw [← zero_sub x]
    exact Expands.sub Expands.zero hx

def Track (a : Vertex n) := ↥(tracks a)
variable {a : Vertex n}

instance : CommRing (Track a) := inferInstanceAs (CommRing (tracks a))

def term : Track a →+* RingAt a :=
  (RingHom.fst _ _).comp (tracks a).subtype

def obs (z : ℂ) : Track a →+* ℂ :=
  (Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp (tracks a).subtype)

lemma obs_joint (x y : Track a) (h : ∀ z, obs z x = obs z y) : x = y := by
  have e : x.val.2 = y.val.2 := funext h
  refine Subtype.ext (Prod.ext ?_ e)
  exact Expands.unique (Expands.congr x.prop (EventuallyEq.of_eq e)) y.prop

lemma lift_base {X : Scheme.{0}} [IsAffine X]
    (b : X.pt (RingAt a)) (c : ℂ → X.pt ℂ)
    (h : ∀ r, X.RegOn Set.univ r →
      Expands (origin a) (b.ev r) (fun z => (c z).ev r)) :
    ∃ t : X.pt (Track a), t.map term = b ∧ ∀ z, t.map (obs z) = c z := by
  let hom : X.regOnSubring Set.univ →+* Track a :=
    (b.evGlobal.prod (RingHom.pi fun z => (c z).evGlobal)).codRestrict (tracks a)
      (fun r => h r.val r.prop)
  obtain ⟨t, ht⟩ := Scheme.pt.evGlobal_bijective.2 hom
  refine ⟨t, Scheme.pt.evGlobal_bijective.1 ?_, fun z => Scheme.pt.evGlobal_bijective.1 ?_⟩
  · rw [Scheme.pt.evGlobal_map, ht]
    rfl
  · rw [Scheme.pt.evGlobal_map, ht]
    rfl

lemma lift_plane {b : S.Y.X.pt (RingAt a)} {c : ℂ → S.Y.X.pt ℂ}
    {t : S.Y.X.pt (Track a)} (hb : t.map term = b) (hc : ∀ z, t.map (obs z) = c z)
    (p : PlanePoint S b) (q : ∀ z, PlanePoint S (c z))
    (hx : Expands (origin a) p.x (fun z => (q z).x))
    (hy : Expands (origin a) p.y (fun z => (q z).y)) :
    ∃ e : S.E.pt t, S.E.map term hb e = p.point ∧
      ∀ z, S.E.map (obs z) (hc z) e = (q z).point := by
  let x : Track a := ⟨(p.x, fun z => (q z).x), hx⟩
  let y : Track a := ⟨(p.y, fun z => (q z).y), hy⟩
  have cubic : y ^ 2 = 4 * x ^ 3 - t.ev S.p * x - t.ev S.q := by
    refine obs_joint _ _ fun z => ?_
    rw [map_pow, map_sub, map_sub, map_mul, map_ofNat, map_pow, map_mul,
      ← Scheme.pt.ev_map _ _ (S.reg_p.mono (Set.subset_univ _)),
      ← Scheme.pt.ev_map _ _ (S.reg_q.mono (Set.subset_univ _)), hc]
    change (q z).y ^ 2 = 4 * (q z).x ^ 3 - (c z).ev S.p * (q z).x - (c z).ev S.q
    exact (q z).cubic
  let p' : PlanePoint S t := ⟨x, y, cubic⟩
  exact ⟨p'.point, p'.natural term hb p rfl rfl,
    fun z => p'.natural (obs z) (hc z) (q z) rfl rfl⟩

lemma choose_valid (S : KSModel M) (i : Fin n) :
    ∃ r : ℂ → ℂ, (∀ z w, Valid S w i (r z)) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), r z = z := by
  classical
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ w, Valid S w i z :=
    eventually_all.mpr fun _ => eventually_valid ..
  obtain ⟨z₀, h₀⟩ := h.exists
  refine ⟨fun z => if ∀ w, Valid S w i z then z else z₀, fun z w => ?_, h.mono fun _ hz => ite_eq_left hz⟩
  dsimp only
  split
  · next hz => exact hz w
  · exact h₀ w

variable {P : BasePoint S} {i : Fin n}

lemma lift_face (T : TestPoint P i) (f : Vertex.full n ⟶ a)
    (r : ℂ → ℂ) (hv : ∀ z w, Valid S w i (r z)) (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), r z = z)
    {t : S.Y.X.pt (Track a)} (hb : t.map term = (P.y n).map (face f))
    (hc : ∀ z, t.map (obs z) = yArc S (r z)) :
    ∃ e : S.E.pt t,
      (M • e).val.map term = (M • T.plane.point).val.map (face f) ∧
      ∀ z, S.E.map (obs z) (hc z) e = arc S (pull f (origin a)) i (r z) := by
  let p := T.plane.map (face f) rfl
  let w := pull f (origin a)
  let q (z) := arcPt S w i (r z) (hv z w)
  have lift {x} {g} (h : Expands w x g) :
      Expands (origin a) (face f x) (fun z => g (r z)) := by
    rw [Expands, sp_face]
    exact AtZero.congr h (hr.mono fun _ hz => congrArg g hz.symm)
  obtain ⟨e, he, he'⟩ := lift_plane hb hc p q (lift (T.expandsX w)) (lift (T.expandsY w))
  refine ⟨e, ?_, fun z => (he' z).trans (point_arc S w i _ (hv z w))⟩
  rw [← AGp.val_map term hb, ← AGp.val_map (face f) rfl, map_nsmul, map_nsmul, he,
    T.plane.natural (face f) rfl p rfl rfl]
/-- Two faces agree after multiplication by the level.

Lift both faces over the same base point of the interpolation ring. Via the
jointly faithful projections, separatedness reduces equality to equality
on the arcs. There it's the period relation. Finally specialize back to
the target vertex. -/
lemma TestPoint.faces (T : TestPoint P i) (f g : Vertex.full n ⟶ a) :
    (M • T.plane.point).val.map (face f) = (M • T.plane.point).val.map (face g) := by
  obtain ⟨r, hv, hr⟩ := choose_valid S i
  obtain ⟨t, hb, hc⟩ := lift_base ((P.y n).map (face f)) (fun z => yArc S (r z)) (fun x hx => by
    rw [Scheme.pt.ev_map _ _ (hx.mono (Set.subset_univ _)), Expands, sp_face]
    refine AtZero.congr (P.y_expands _ x hx) (hr.mono fun z hz => ?_)
    dsimp only
    rw [hz]
    exact valAt_eq S x hx z)
  obtain ⟨e, he, he'⟩ := lift_face T f r hv hr hb hc
  obtain ⟨d, hd, hd'⟩ := lift_face T g r hv hr (hb.trans (P.y_face f g)) hc
  have agree : (M • e).val = (M • d).val := by
    refine jointly_equal S.E.alg.π obs obs_joint
      ((M • e).property.trans (M • d).property.symm) fun z => ?_
    rw [← AGp.val_map _ (hc z), ← AGp.val_map _ (hc z), map_nsmul, map_nsmul, he', hd',
      arc_period S (pull f _) (pull g (origin a))]
  rw [← he, ← hd, agree]

lemma cubeTest (S : KSModel M) (n : ℕ) : Nonempty (AnnulusTest S (cube n)) := by
  obtain ⟨P⟩ := exists_basePoint S
  let T (i : Fin n) := (testPoint P i).some
  exact ⟨{
    base := P.y n
    preE i := (T i).plane.point
    scale := P.s n
    base_faces := P.y_face
    faces f g i := (T i).faces f g
    affine i := (T i).plane.spec.1
    unit_y i := by
      change IsUnit ((T i).plane.point.val.ev S.y)
      rw [(T i).plane.spec.2.2]
      exact (T i).unit
    Dx i j := by
      change D (some j) ((T i).plane.point.val.ev S.x) =
        if i = j then P.s n * (T i).plane.point.val.ev S.y else 0
      rw [(T i).plane.spec.2.1, (T i).plane.spec.2.2]
      exact (T i).deriv j
    Dbase := P.y_Dtor
    beta := P.beta
    extract := P.extract
  }⟩

theorem HasAnnulusTests.assemblyStep : HasAnnulusTests :=
  fun S n => ⟨cube n, cubeTest S n⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate
