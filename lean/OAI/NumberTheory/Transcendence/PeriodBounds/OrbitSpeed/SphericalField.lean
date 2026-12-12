module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.EllipticEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FrameChanges
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SphereReversal
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The spherical field

M(1,−1) has a direct reading by the cost of a field on an actual sphere.
To compute the cost, recenter by unitary transformations of the sphere
of lines. In particular, primitive conventions are exactly as for the disk.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Orb
open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Frobenius Cabin ComplexConjugate

/-! ## A unitary section -/

def weight (z : ℂ) : ℝ := (1 + ‖z‖ ^ 2)⁻¹
lemma weight_pos (z : ℂ) : 0 < weight z := by unfold weight; positivity

def ray := lMap 1 (-1)

def mast (z : ℂ) : Two := Real.sqrt (weight z) • (1 + ray z)

lemma flip (z : ℂ) : 1 + ray z = twoByTwo 1 z (-conj z) 1 := by
  change (1 + l 1 (-1) z) = _
  ext (_|_) (_|_) <;> simp [l,twoByTwo]

lemma mast_zero : mast 0 = 1 := by simp [mast,weight]

lemma unitary (z : ℂ) : star (mast z) * mast z = 1 := by
  -- Cf Peel factory pivot (OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Potential).
  have h : star (1 + ray z) * (1 + ray z) = (1 + ‖z‖^2) • (1 : Two) := by
    simp only [flip,two_star,two_mul]
    ext (_|_) (_|_) : 2 <;> simp [twoByTwo,Complex.mul_conj']
    rw [mul_comm,Complex.mul_conj',add_comm]
  rw [mast, star_smul, star_trivial, smul_mul_smul_comm, h, ← sq,
    Real.sq_sqrt (weight_pos z).le, smul_smul, weight, inv_mul_cancel₀ (by positivity), one_smul]

lemma vet (z : ℂ) : (mast z).det ≠ 0 := vet_unitary (unitary z)

lemma mast_jet : HasStrictFDerivAt mast ray 0 := by
  have w : HasStrictFDerivAt weight (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using! (hasStrictDerivAt_inv (by simp)).comp_hasStrictFDerivAt _
      ((hasStrictFDerivAt_norm_sq (0:ℂ)).const_add 1)
  have d := (w.sqrt (weight_pos _).ne').smul ((ray.hasStrictFDerivAt (x := 0)).const_add 1)
  have h : HasStrictFDerivAt mast ((1 : ℝ) • ray) 0 := by
    simpa [-one_smul, show weight 0 = 1 by simp [weight]] using! d
  rwa [one_smul] at h

def through (z w : ℂ) : ℂ := (w - z)/(1 + conj z * w)

lemma clip (z : ℂ) : 1 + conj z * z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm,Complex.mul_conj']; push_cast; rfl

lemma clip_ne (z : ℂ) : 1 + conj z * z ≠ 0 := by
  rw [clip]
  exact_mod_cast show (1:ℝ)+‖z‖^2 ≠ 0 by positivity

lemma through_deriv (z : ℂ) :
    HasStrictFDerivAt (through z) (weight z • (ContinuousLinearMap.id ℝ ℂ)) z := by
  let q (w : ℂ) : ℂ := (1 + conj z * w)⁻¹
  have v : ContDiffAt ℝ 1 q z := by unfold q; fun_prop (disch := exact clip_ne z)
  have e : q z = weight z := by unfold q weight; rw [clip,Complex.ofReal_inv]
  rw [show through z = (fun x => id x - z) * q from funext fun _ => div_eq_mul_inv ..]
  simpa [e] using! ((hasStrictFDerivAt_id z).sub_const z).mul (v.hasStrictFDerivAt (by simp))

lemma jet (z : ℂ) : HasStrictFDerivAt (mast ∘ through z) (weight z • ray) z := by
  have d : HasStrictFDerivAt mast ray (through z z) := by simpa [through] using mast_jet
  have e : ray.comp (weight z • ContinuousLinearMap.id ℝ ℂ) = weight z • ray := by
    ext v : 1
    exact ray.map_smul _ _
  rw [← e]
  exact d.comp _ (through_deriv z)

/-! ## Moving the line -/

lemma unit_axis (g : Two) (hg : star g * g = 1) (h : g false true = 0) :
    ∃ u v, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ g = split u v := by
  have a := Matrix.ext_iff.mpr hg true true
  have b := Matrix.ext_iff.mpr hg true false
  simp [Matrix.mul_apply,h,Matrix.star_apply] at a b
  have e := b.resolve_left (right_ne_zero_of_mul (by rw [a]; simp))
  have m (i) : ‖g i i‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    have := congrArg (‖·‖) (Matrix.ext_iff.mpr hg i i)
    cases i <;> simpa [Matrix.mul_apply,Matrix.star_apply,h,e,sq] using this
  refine ⟨_,_,m false,m true,?_⟩
  rw [split_eq]
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo,h,e]

lemma adj (z : ℂ) : star (star (mast z)) * star (mast z) = 1 := by
  rw [star_star,mul_eq_one_comm]; exact unitary z

lemma vet_adj (z : ℂ) : (star (mast z)).det ≠ 0 := vet_unitary (adj z)

lemma centered (z : ℂ) :
    ∀ᶠ w in 𝓝 z, let g := star (mast z) * mast w
      g false true = through z w * g true true := by
  have c : ContinuousAt (fun w => 1 + conj z * w) z := by fun_prop
  filter_upwards [c.eventually_ne (clip_ne z)] with w hw
  rw [mast,mast,star_smul,star_trivial,smul_mul_smul_comm,flip,flip,two_star,two_mul]
  simp [through,twoByTwo]
  rw [div_mul_eq_mul_div, eq_div_iff hw]
  ring

lemma unit_product {g k : Two} (hg : star g * g = 1) (hk : star k * k = 1) :
    star (g*k) * (g*k) = 1 := by rw [star_mul,mul_assoc,← mul_assoc _ g,hg,one_mul,hk]

def line : OnePoint ℂ → Two :=
  fun s => s.elim cross mast

lemma line_vet (s) : (line s).det ≠ 0 := by
  cases s with
  | infty => exact vet_cross
  | coe z => exact vet z

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [Cabin] {t : Therm}
  {a b : ComplexState A t Unit}

def field (a b : ComplexState A t Unit) (s) := (pair a b).wire (line s)

lemma steer (ha : a.Maxwell) (hb : b.Maxwell)
    (g : Two) (hg : star g * g = 1) (z : ℂ)
    (e : g false true = z * g true true) :
    (pair a b).wire g = (pair a b).wire (mast z) := by
  have k : (star (mast z) * g) false true = 0 := by
    rw [mast,star_smul,smul_mul_assoc,flip,two_star]
    simp [Matrix.mul_apply,e,twoByTwo]
  have u : star (star (mast z)*g) * (star (mast z)*g) = 1 := by
    exact unit_product (adj z) hg
  obtain ⟨p,q,hp,hq,r⟩ := unit_axis _ u k
  nth_rw 2 [← phase_fix ha hb hp hq]
  rw [← r, ← StateSpace.wire_mul (vet z) (vet_unitary u), ← mul_assoc,
    mul_eq_one_comm.mp (unitary z), one_mul]

lemma field_sea (ha : a.Maxwell) (hb : b.Maxwell) :
    field a b ∘ Sail.sea = StateSpace.wire cross ∘ (field a b ∘ Sail.land) := by
  funext z
  change field a b (Sail.sea z) = ((pair a b).wire (mast z)).wire cross
  rw [← StateSpace.wire_mul vet_cross (vet _)]
  obtain rfl|hz := eq_or_ne z 0
  · rw [mast_zero,mul_one,Sail.sea_zero]; rfl
  rw [Sail.sea_apply,Sail.invert_coe hz]
  refine (steer ha hb _ (unit_product (by rw [star_cross,cross_square]) (unitary z)) z⁻¹ ?_).symm
  rw [mast,mul_smul_comm,flip,cross,two_mul]
  simp [twoByTwo]
  field_simp

lemma lip (ha : a.Maxwell) (hb : b.Maxwell)
    (k : LocallyLipschitzOn univ (field a b ∘ Sail.land)) :
    Lip (field a b) := by
  -- Transporting through charts as `Lip.comp_hol` (DiskReturn.Liquid).
  have j : LocallyLipschitzOn univ (field a b ∘ Sail.sea) := by
    rw [field_sea ha hb]
    rw [locallyLipschitzOn_univ] at k ⊢
    exact (StateSpace.isometry_wire vet_cross).lipschitzWith.locallyLipschitz.comp k
  intro c z hz
  obtain ⟨d,hd,m⟩ : ∃ d : Tile (OnePoint ℂ), c z ∈ d.target ∧
      LocallyLipschitzOn univ (field a b ∘ d) := by
    cases c z with
    | infty => exact ⟨_, by simp,j⟩
    | coe w => exact ⟨_, by simp,k⟩
  obtain ⟨K,s,hs,f⟩ := locallyLipschitzOn_univ.mp m (d.symm (c z))
  obtain ⟨_,_,p,q⟩ := hold_of_tile d (c.hol hz) hd hs f.holderOnWith
  exact ⟨_,_,mem_nhdsWithin_of_mem_nhds p,holderOnWith_one.mp q⟩

/-! ## Total cost -/

variable [A.Spry] {P : PairGauge}

lemma density (p : Matches P) (h : Edge a b)
    {B : Form (ComplexState A t Bool)} (hb : Appraisal B) :
    Lip (field a b) ∧ ∀ᵐ z : ℂ,
      B.cost (field a b ∘ Sail.land) z = weight z ^ 2 * P.M a b 1 (-1) := by
  obtain ⟨D,M⟩ := tuneGL hb h.2.2
  obtain ⟨k,m⟩ := M.test isOpen_univ (field a b ∘ Sail.land) (fun z => weight z • ray)
    (fun z _ => ⟨_,_,StateSpace.isometry_wire (vet_adj z),hb.action (vet_adj z),
      show mast (through z z) = _ by simp [through,mast_zero],jet z,
      (centered z).mono fun w e => ⟨vet _,by
        change ((pair a b).wire (mast w)).wire _ = _
        rw [← StateSpace.wire_mul (vet_adj z) (vet w)]
        exact steer h.1 h.2.1 _ (unit_product (adj z) (unitary w)) _ e⟩⟩)
  rw [Measure.restrict_univ] at m
  refine ⟨lip h.1 h.2.1 k,m.mono fun z e => ?_⟩
  rw [e.cost,match_M p h hb (M.asFormula hb).bill]
  exact D.bill_scale ..

def factor : ℝ := ∫ z : ℂ, weight z ^ 2

omit [Digit] [Cabin] in
lemma integrable : Integrable (fun z : ℂ => weight z ^ 2) := by
  apply (integrable_rpow_neg_one_add_norm_sq (r := 4) (by norm_num)).congr
  refine .of_forall fun z => ?_
  dsimp only
  rw [show -(4:ℝ)/2 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, weight,inv_pow]

omit [Digit] [Cabin] in
lemma pos : 0 < factor :=
  integral_pos_of_integrable_nonneg_nonzero (by unfold weight; fun_prop (disch := intro; positivity))
    integrable (fun _ => sq_nonneg _) (pow_ne_zero _ (weight_pos 0).ne')

variable [MeshCosts.Wash.{1}]

lemma fee (p : Matches P) (h : Edge a b) :
    Lip (field a b) ∧ cost (field a b) = ENNReal.ofReal (factor * P.M a b 1 (-1)) := by
  obtain ⟨l,m⟩ := density p h tariff
  refine ⟨l,?_⟩
  have t := FieldRecovery.globe_bill tariff.valid.toLocal l
  rw [tariff.valid.closed _ l] at t
  rw [t,factor,← integral_mul_const,ofReal_integral_eq_lintegral_ofReal (integrable.mul_const _)
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) ((meterAt p).psd h _ _))]
  exact lintegral_congr_ae (m.mono fun _ e => congrArg ENNReal.ofReal e)

lemma convex [FieldRecovery.SurfaceCosts.{1}] (p : Matches P) (h : Edge a b)
    {c d : ComplexState A t Unit} (k : Edge c d) (r : unitInterval) :
    P.M (chord a c r) (chord b d r) 1 (-1) ≤
      (1-(r:ℝ))*P.M a b 1 (-1) + r*P.M c d 1 (-1) := by
  obtain ⟨f,f'⟩ := fee p h
  obtain ⟨g,g'⟩ := fee p k
  have : Nonempty (ComplexState A t Bool) := ⟨pair a b⟩
  have lin : (fun s => chord (field a b s) (field c d s) r) =
      field (chord a c r) (chord b d r) := by
    funext s
    rw [field,field,field,← pair_chord,(StateSpace.isometry_wire (line_vet s)).map_chord]
  have nn (mult : ℝ) (m : 0 ≤ mult) {i j : ComplexState A t Unit} (e : Edge i j) :
      0 ≤ mult * (factor * P.M i j 1 (-1)) :=
    mul_nonneg m (mul_nonneg pos.le ((meterAt p).psd e _ _))
  have rp := sub_nonneg.mpr r.prop.2
  have t := FieldRecovery.SurfaceCosts.temper.convex f.hold g.hold r
  rw [lin,(fee p (domains.edge.convex h k r)).2,f',g',
      ← ENNReal.ofReal_mul rp, ← ENNReal.ofReal_mul r.prop.1,
      ← ENNReal.ofReal_add (nn _ rp h) (nn _ r.prop.1 k),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (nn _ rp h) (nn _ r.prop.1 k))] at t
  exact le_of_mul_le_mul_left (t.trans_eq (by ring)) pos

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Orb

/-! ## All ratios -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set
open scoped Cabin

private lemma ratio {α γ : ℝ} (a : α ≠ 0) (b : γ ≠ 0) :
    ∃ r y σ : ℝ, (σ = 1 ∨ σ = -1) ∧ α = y * (Real.exp r * 1) ∧ γ = y * (Real.exp (-r) * σ) := by
  let r := -(Real.log |γ/α|/2)
  obtain ⟨σ,hσ,t⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |γ/α| * σ = γ/α :=
    (le_total 0 (γ/α)).elim (fun h => ⟨1,.inl rfl,by rw [mul_one,abs_of_nonneg h]⟩)
      (fun h => ⟨-1,.inr rfl,by rw [mul_neg_one,abs_of_nonpos h,neg_neg]⟩)
  refine ⟨r,α*Real.exp (-r),σ,hσ,?_,?_⟩
  · rw [mul_one,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  · rw [mul_assoc,← mul_assoc (Real.exp (-r)), ← Real.exp_add,
      show -r + -r = Real.log |γ/α| by unfold r; ring, Real.exp_log (abs_pos.mpr (div_ne_zero b a)),
      t, mul_div_cancel₀ _ a]

section
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] [Cabin] {t : Therm}
    {a b c d : ComplexState A t Unit} {P : PairGauge}

lemma M_joint (p : Matches P) (h : Edge a b) :
    Continuous (fun x : ℝ × ℝ => P.M a b x.1 x.2) := by
  conv in P.M _ _ _ _ => rw [(meterAt p).quadratic h]
  fun_prop

lemma M_scale (p : Matches P) (h : Edge a b) (α γ s : ℝ) :
    P.M a b (s*α) (s*γ) = s^2 * P.M a b α γ := by
  obtain ⟨D,e⟩ := h.probe p
  rw [e,probe_scale]

lemma M_convex [FieldRecovery.SurfaceCosts.{1}] [MeshCosts.Wash.{1}] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]
    [Mission] (Q : LevelThreeModel) (p : Matches P) (h : Edge a b) (k : Edge c d)
    (r : unitInterval) (α γ : ℝ) :
    P.M (chord a c r) (chord b d r) α γ ≤
      (1-(r:ℝ))*P.M a b α γ + r*P.M c d α γ := by
  have m := domains.edge.convex h k r
  refine closure_minimal ?_ (isClosed_le (M_joint p m)
    (((M_joint p h).const_mul (1-(r:ℝ))).add ((M_joint p k).const_mul (r:ℝ))))
    ((dense_compl_singleton (0:ℝ)).prod (dense_compl_singleton (0:ℝ)) (α,γ))
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨s,u,σ,hσ,v,w⟩ := ratio hx hy
  dsimp at v w
  simp only [mem_ofPred_eq,Pi.add_apply]
  rw [v,w,M_scale p h,M_scale p k,M_scale p m,
      ← M_steer p h, ← M_steer p k, ← M_steer p m,(StateSpace.isometry_dial s).map_chord,
      mul_left_comm _ (u^2), mul_left_comm _ (u^2), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases hσ with rfl|rfl
  · exact Wave.convex Q p (formulas.arc_of (h.steer s)) (formulas.arc_of (k.steer s)) r
  · exact Orb.convex p (h.steer s) (k.steer s) r

end

theorem Laws.of_prerequisites [Cabin] [FieldRecovery.SurfaceCosts.{1}] [MeshCosts.Wash.{1}] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]
    [Keel] [Expo.CostSemicontinuity.{1}] [Triad] [Mission] : Laws where
  domains := Vec.domains
  atA := by
    intro _ _ _ _ _ t _ p
    obtain ⟨Q⟩ := Triad.reef
    exact {
      convex_M := M_convex Q p
      convex_H := Wave.convex Q p
      turn_M := M_turn p
      turn := H_turn p
      compare := Wave.compare Q p
      slice := Wave.slice Q p
      dial := Wave.dial Q p
      rebase := Wave.rebase Q p
      shift := fun h s => Wave.rebase Q p h (t.offset s) (by simp)
      H_le := Wave.bound p
      lsc := Wave.lsc Q p }

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
