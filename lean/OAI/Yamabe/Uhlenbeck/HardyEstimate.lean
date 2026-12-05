module

public import OAI.Yamabe.Uhlenbeck.HardyCurrents
public import OAI.Yamabe.Uhlenbeck.EnergyThreshold
public import OAI.Yamabe.Uhlenbeck.LpUniform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.LinearCombination
import OAI.Yamabe.Uhlenbeck.LpPowers

namespace OAI

/-! # Hardy estimate: integration, Sobolev and scalar application -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Yamabe.Uhlenbeck.Estimates.Hardy

section

/-! ## Integrated Hardy estimate and absorption -/

/-- The scalar Sobolev estimate used here. -/
public structure SobolevEstimate (S : ℝ) : Prop where
  nonneg : 0 ≤ S
  bound {s : Set E4} {f g : E4 → ℝ} {B : ℝ}
    (hs : IsOpen s) (reg : ContDiffOn ℝ 1 f s) (nn : ∀ x ∈ s, 0 ≤ f x)
    (cpt : ∃ K, IsCompact K ∧ K ⊆ s ∧ ∀ x ∉ K, f x = 0)
    (grad : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ √(f x) * (32 * √(g x)))
    (h : LpBound (volume.restrict s) 1 g B) :
    LpBound (volume.restrict s) 2 f (S*B)

@[expose] public def threshold (S : ℝ) := 1 / (400 * (1 + S))

public lemma threshold_pos {S : ℝ} (hS : 0 ≤ S) : 0 < threshold S := by
  unfold threshold
  positivity

private def cost (E U F : ℝ) := 20200 * F + (4000 * E^2) * U

local notation "μ" r:max => volume.restrict (region true r)

section

variable {S U F r E : ℝ} {φ w u v f k : E4 → ℝ} {q : Fin 4 → E4 → ℝ}
  (h : Currents r q u v f k) (hw : Weight w u) (hc : Cutoff r E φ)

include h hw hc

private lemma step {D : ℝ}
    (hu : LpBound (μ r) 1 (fun x => w x * u x) U)
    (hf : LpBound (μ r) 1 (fun x => w x * f x) F)
    (hk : LpBound (μ r) 2 k (threshold S))
    (hd : LpBound (μ r) 2 (density φ w u) D) :
    LpBound (μ r) 1 (energy φ w u v)
      (cost E U F + 200 * (threshold S * D)) := by
  obtain ⟨K,hK,hKs,hz⟩ := hc.support
  exact bound_of_diverg (test φ w u q) 200 (isOpen_region ..) hK hKs
    (h.test_reg hw hc) (fun i x hx => Currents.test_zero i (hz x hx))
    (((hf.norm.const_mul_of_nonneg (by norm_num)).add
      (hu.const_mul_of_nonneg (by positivity))).add
      ((hk.mul hd).const_mul_of_nonneg (by norm_num)))
    (fun _ hx => h.energy_le hw hc hx)

omit h hw in
private lemma density_cpt :
    ∃ K, IsCompact K ∧ K ⊆ region true r ∧ ∀ x ∉ K, density φ w u x = 0 := by
  obtain ⟨K,hK,hKs,hz⟩ := hc.support
  exact ⟨K,hK,hKs, fun x hx => by simp [density, hz x hx]⟩

private lemma density_mem : MemLp (density φ w u) 2 (μ r) := by
  obtain ⟨K,hK,hKs,hz⟩ := density_cpt (w := w) (u := u) hc
  have cont := (h.density_reg hw hc).continuousOn
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (cont.mono hKs)
  apply MemLp.of_bound (cont.aestronglyMeasurable (isOpen_region ..).measurableSet) (max M 0)
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ K
  · exact (hM x hx).trans (le_max_left ..)
  · rw [hz x hx, norm_zero]
    exact le_max_right ..

omit h hw hc in
private lemma absorb {B D C : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hD : D ≤ S*B)
    (eqn : B = C + 200 * (threshold S * D)) : B ≤ 2*C := by
  have pos := threshold_pos hS
  have small : 400 * threshold S * S ≤ 1 := by
    unfold threshold
    field_simp
    linarith
  linear_combination 2*eqn + (400 * threshold S)*hD + B*small

private lemma global (sob : SobolevEstimate S)
    (hu : LpBound (μ r) 1 (fun x => w x * u x) U)
    (hf : LpBound (μ r) 1 (fun x => w x * f x) F)
    (hk : LpBound (μ r) 2 k (threshold S)) :
    LpBound (μ r) 1 (energy φ w u v) (2 * cost E U F) ∧
    LpBound (μ r) 2 (density φ w u) (S * (2 * cost E U F)) := by
  have he := step h hw hc hu hf hk (LpBound.self (density_mem h hw hc))
  have hd := sob.bound (isOpen_region ..) (h.density_reg hw hc)
    (fun _ => h.density_nn hw) (density_cpt hc) (fun _ => h.density_grad hw hc) he
  have bound := absorb sob.nonneg he.nonneg hd.lpNorm_le rfl
  exact ⟨he.trans bound, hd.trans (mul_le_mul_of_nonneg_left bound sob.nonneg)⟩

private lemma local_estimate (sob : SobolevEstimate S)
    (hu : LpBound (μ r) 1 (fun x => w x * u x) U)
    (hf : LpBound (μ r) 1 (fun x => w x * f x) F)
    (hk : LpBound (μ r) 2 k (threshold S))
    {K : Set E4} (hK : IsCompact K) (hKs : K ⊆ region true r)
    (hφ : ∀ x ∈ K, 1/2 ≤ φ x) :
    LpBound (volume.restrict K) 1 (fun x => w x * v x) (4 * (2 * cost E U F)) ∧
    LpBound (volume.restrict K) 2 (fun x => w x * u x) (4 * (S * (2 * cost E U F))) := by
  obtain ⟨he, hd⟩ := global h hw hc sob hu hf hk
  have cut x (hx : x ∈ K) : 1 ≤ 4 * φ x ^ 2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) (hφ x hx) 2]
  constructor
  · apply ((he.subset hKs).const_mul_of_nonneg (by norm_num)).mono_on' hK.measurableSet
    intro x hx
    have wn := h.wn hw (hKs hx)
    have vn := h.vn (hKs hx)
    rw [Real.norm_of_nonneg (mul_nonneg wn vn), energy]
    have rem : 0 ≤ u x * ∑ i, d i φ x ^ 2 :=
      mul_nonneg (h.un (hKs hx)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linear_combination (w x * v x)*cut x hx + (4 * w x)*rem
  · apply ((hd.subset hKs).const_mul_of_nonneg (by norm_num)).mono_on' hK.measurableSet
    intro x hx
    have wn := h.wn hw (hKs hx)
    have un := h.un (hKs hx)
    rw [Real.norm_of_nonneg (mul_nonneg wn un), density]
    linear_combination (w x * u x)*cut x hx

end

public lemma punctured_sub (punc : Bool) {s r : ℝ} (hr : s ≤ r) :
    region true s ⊆ region punc r :=
  fun _ hx => ⟨hx.1.trans_le hr, fun _ => hx.2 rfl⟩

private lemma punctured_measure (punc : Bool) (s : ℝ) :
    volume.restrict (region punc s) = μ s := by
  have h : ∀ᵐ x : E4, x ≠ 0 := by
    simp [ae_iff]
  exact Measure.restrict_congr_set (h.mono fun x hx =>
    propext ⟨fun hx' => ⟨hx'.1, fun _ => hx⟩, fun hx' => ⟨hx'.1, fun _ => hx⟩⟩)

local notation "ν" p:max r:max => volume.restrict (region p r)

/-- Full scalar estimate, uniform in families. -/
public lemma interior {I : Type*} {l : Filter I} {punc : Bool}
    {S s r : ℝ} (sob : SobolevEstimate S) (hs : 0 < s) (hr : s < r)
    {u v f k w : I → E4 → ℝ}
    (curr : ∀ᶠ i in l, ∃ q, Currents r q (u i) (v i) (f i) (k i))
    (wt : ∀ i, Weight (w i) (u i))
    (hu : UniformLpBound l (ν punc r) 1 (fun i x => w i x * u i x))
    (hf : UniformLpBound l (ν punc r) 1 (fun i x => w i x * f i x))
    (hk : ∀ᶠ i in l, LpBound (ν punc r) 2 (k i) (threshold S)) :
    UniformLpBound l (ν punc s) 1 (fun i x => w i x * v i x) ∧
    UniformLpBound l (ν punc s) 2 (fun i x => w i x * u i x) := by
  rw [punctured_measure] at hu hf hk ⊢
  obtain ⟨U,hu⟩ := hu
  obtain ⟨F,hf⟩ := hf
  obtain ⟨E,hE⟩ := cutoffs hs hr
  let C := 2 * cost E U F
  suffices h : ∀ᶠ i in l,
      LpBound (μ s) 1 (fun x => w i x * v i x) (4*C) ∧
      LpBound (μ s) 2 (fun x => w i x * u i x) (4*(S*C)) by
    exact ⟨⟨_, h.mono (fun _ => And.left)⟩, ⟨_, h.mono (fun _ => And.right)⟩⟩
  filter_upwards [curr,hu,hf,hk] with i h hu hf hk
  obtain ⟨q,h⟩ := h
  constructor
  · apply LpBound.of_compact (isOpen_region ..) one_ne_zero
    intro K hK hKs
    obtain ⟨_,hc,hφ⟩ := hE K hK hKs
    exact (local_estimate h (wt i) hc sob hu hf hk hK
      (hKs.trans (region_mono hr.le)) hφ).1
  · apply LpBound.of_compact (isOpen_region ..) (by norm_num)
    intro K hK hKs
    obtain ⟨_,hc,hφ⟩ := hE K hK hKs
    exact (local_estimate h (wt i) hc sob hu hf hk hK
      (hKs.trans (region_mono hr.le)) hφ).2

public lemma interior_one {I : Type*} {l : Filter I} {punc : Bool}
    {S s r : ℝ} (sob : SobolevEstimate S) (hs : 0 < s) (hr : s < r)
    {u v f k : I → E4 → ℝ}
    (curr : ∀ᶠ i in l, ∃ q, Currents r q (u i) (v i) (f i) (k i))
    (hu : UniformLpBound l (ν punc r) 1 u)
    (hf : UniformLpBound l (ν punc r) 1 f)
    (hk : ∀ᶠ i in l, LpBound (ν punc r) 2 (k i) (threshold S)) :
    UniformLpBound l (ν punc s) 1 v ∧ UniformLpBound l (ν punc s) 2 u := by
  simpa only [one_mul] using interior (w := fun _ _ => 1) sob hs hr curr
    (fun _ => .inl rfl) (by simpa only [one_mul] using hu)
    (by simpa only [one_mul] using hf) hk

end

section

/-! ## Sobolev instance for estimate -/

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}

public lemma ulp_of_sq {I V : Type*} [NormedAddCommGroup V]
    {l : Filter I} {f : I → X → V}
    (h : UniformLpBound l μ p (fun i x => ‖f i x‖^2)) (hq : p*2 = q) :
    UniformLpBound l μ q f := by
  obtain ⟨B,h⟩ := h
  rw [← hq]
  exact ⟨√B,h.mono fun _ hi => hi.of_sq (mul_comm ..)⟩

end

public def sobConst : ℝ := (32 * gnsConst)^2

public lemma sob_actual : SobolevEstimate sobConst where
  nonneg := sq_nonneg _
  bound {s f g B} hs reg nn cpt grad h := by
    have sqf : EqOn (fun x => ‖√(f x)‖^2) f s := by
      intro x hx
      simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (nn x hx)]
    have hg := h.sqrt (q := 2)
    have hf : LpBound (volume.restrict s) 4 (fun x => √(f x)) (gnsConst * (32 * √B)) := by
      refine gns_on hs (reg.congr sqf) ?_ ?_
        (hg.const_mul_of_nonneg (by norm_num))
      · obtain ⟨K,hK,hKs,hz⟩ := cpt
        exact ⟨K,hK,hKs, fun x _ hx => by rw [hz x hx, Real.sqrt_zero]⟩
      · intro x hx
        rw [(sqf.eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (by positivity)]
        exact grad x hx
    rw [show sobConst*B = (gnsConst * (32 * √B)) * (gnsConst * (32 * √B)) from by
      unfold sobConst
      linear_combination -(32 * gnsConst)^2 * Real.sq_sqrt h.nonneg]
    refine (hf.mul_norm hf).congr_on hs.measurableSet ?_
    exact fun _ hx => by rw [← sq]; exact sqf hx

public lemma small_threshold : 16 * hardySmall ≤ threshold sobConst := by
  refine (mul_le_mul_of_nonneg_left small_formula (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  unfold threshold sobConst
  field_simp
  norm_num

end

section

/-! ## The Hardy estimate applied to a scalar current -/

variable {r C M : ℝ} {h H : E4 → ℝ}
  {P : Fin 4 → E4 → ℝ} {e : Fin 4 → E4 → E4}

/-- Convert from directional derivatives in a frame to
divergence in coordinates. -/
private def flux (P : Fin 4 → E4 → ℝ) (e : Fin 4 → E4 → E4)
    (i : Fin 4) (x : E4) := ∑ j, P j x * e j x i

private lemma sum_bound {a : Fin 4 → ℝ} {b : ℝ} (h : ∀ i, |a i| ≤ b) :
    |∑ i, a i| ≤ 4 * b :=
  (Finset.abs_sum_le_sum_abs ..).trans (by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

private lemma de_bound {e : E4 → E4} {x : E4} (he : DifferentiableAt ℝ e x)
    (i : Fin 4) :
    |d i (fun x => e x i) x| ≤ ‖fderiv ℝ e x‖ := by
  change |d i (E4.proj i ∘ e) x| ≤ _
  rw [d, ((E4.proj i).hasFDerivAt.comp x he.hasFDerivAt).fderiv]
  exact (Rn.norm_apply_le _ _).trans (by simpa using (fderiv ℝ e x).le_opNorm (E4.basis i))

private lemma flux_info {x : E4} {b : ℝ} (hb : 0 ≤ b)
    (hP : ∀ j, DifferentiableAt ℝ (P j) x)
    (he : ∀ j, DifferentiableAt ℝ (e j) x)
    (hPb : ∀ j, |P j x| ≤ b)
    (heM : ∀ j, ‖e j x‖ ≤ M ∧ ‖fderiv ℝ (e j) x‖ ≤ M) :
    (∀ i, |flux P e i x| ≤ 4 * (b * M)) ∧
    (∑ j, fderiv ℝ (P j) x (e j x)) ≤ diverg (flux P e) x + 16 * (b * M) := by
  constructor
  · intro i
    refine sum_bound fun j => ?_
    rw [abs_mul]
    exact mul_le_mul (hPb j) ((Rn.norm_apply_le _ _).trans (heM j).1)
      (abs_nonneg _) hb
  · have he' i j : DifferentiableAt ℝ (fun x => e j x i) x :=
      (E4.proj i).differentiableAt.comp x (he j)
    rw [← sub_le_iff_le_add']
    unfold diverg flux
    simp only [fderiv_eq, d_sum (fun j => (hP j).fun_mul (he' _ j))]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, show (16:ℝ) = 4*4 by norm_num, mul_assoc]
    refine (le_abs_self _).trans (sum_bound fun i => ?_)
    rw [← Finset.sum_sub_distrib]
    refine sum_bound fun j => ?_
    rw [d_mul (hP j) (he' i j), ← sub_sub, sub_self, zero_sub, abs_neg, abs_mul]
    exact mul_le_mul (hPb j) ((de_bound (he j) i).trans (heM j).2)
      (abs_nonneg _) hb

private def size (C M : ℝ) := (4000*C*M)^2
private def force (C M H : ℝ) := C*(1+‖H‖) + (500*(C + 16*C*M))^2

private lemma scalarJet {Q H a : ℝ} {q : Fin 4 → ℝ}
    (hC : 0 ≤ C)
    (hq : ∀ i, |q i| ≤ 4 * (C*a*M))
    (div : a^2 ≤ Q + 16*(C*a*M) + C*(1+a+H)) :
    let D := force C M H + 10^(-6:ℤ)*a^2
    Jet (size C M) (a^2) D (fun _ => 0) q ∧ a^2 ≤ Q + D := by
  intro D
  have un : 0 ≤ size C M := sq_nonneg _
  have fn : 0 ≤ force C M H := by unfold force; positivity
  have dn : 0 ≤ D := by dsimp [D]; positivity
  constructor
  · refine ⟨un, sq_nonneg _, dn, ?_, ?_, ?_⟩
    · intro i
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · intro i
      rw [zero_sub, neg_sq, ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hq i) _).trans ?_
      dsimp [D]
      rw [mul_add]
      refine le_add_of_nonneg_of_le (mul_nonneg un fn) ?_
      unfold size
      exact le_of_eq (by ring)
    · intro s x
      simp only [mul_zero, zero_add]
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  · dsimp [D, force]
    have hH : H ≤ ‖H‖ := le_abs_self _
    linear_combination div + C*hH + sq_nonneg (a/1000 - 500*(C + 16*C*M))

private lemma scalar_currents
    (hC : 0 ≤ C)
    (hP : ∀ j, ContDiffOn ℝ 1 (P j) (region true r))
    (he : ∀ j, ContDiffOn ℝ 1 (e j) (region true r))
    (heM : ∀ x ∈ region true r, ∀ j, ‖e j x‖ ≤ M ∧ ‖fderiv ℝ (e j) x‖ ≤ M)
    (hb : ∀ x ∈ region true r, (∀ j, |P j x| ≤ C * h x) ∧
      h x ^ 2 ≤ (∑ j, fderiv ℝ (P j) x (e j x)) + C * (1 + h x + H x)) :
    Currents r (flux P e) (fun _ => size C M) (fun x => h x ^ 2)
      (fun x => force C M (H x)) (fun _ => 0) := by
  refine ⟨contDiffOn_const, ?_, ?_⟩
  · exact fun i => ContDiffOn.sum fun j _ =>
      (hP j).mul ((E4.proj i).contDiff.comp_contDiffOn (he j))
  · intro x hx
    have hs := isOpen_region true r
    obtain ⟨hPb,div⟩ := hb x hx
    obtain ⟨hq,hdiv⟩ := flux_info ((abs_nonneg _).trans (hPb 0))
      (fun j => dat hs hx (hP j))
      (fun j => ((he j).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero)
      hPb (heM x hx)
    obtain ⟨jet,hdiv⟩ := scalarJet hC hq (div.trans (add_le_add hdiv le_rfl))
    exact ⟨_,_,jet, by simp [d], le_rfl, by simpa using hdiv⟩

public theorem caccioppoli_sq {S : ℝ} (sob : SobolevEstimate S) {I : Type*}
    {l : Filter I} {punc : Bool} {r : ℝ}
    {h H : I → E4 → ℝ}
    {P : I → Fin 4 → E4 → ℝ} {e : I → Fin 4 → E4 → E4}
    (hH : InteriorLpBound l punc r 1 H)
    (hP : ∀ᶠ i in l, ∀ j, ContDiffOn ℝ 1 (P i j) (region punc r))
    (he : ∀ᶠ i in l, ∀ j, ContDiffOn ℝ 1 (e i j) (region punc r))
    (he0 : ∀ j, InteriorLpBound l punc r ∞ (fun i => e i j))
    (he1 : ∀ j, InteriorLpBound l punc r ∞ (fun i => fderiv ℝ (e i j)))
    (hb : ∀ s, 0 < s → s < r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in l, ∀ x ∈ region punc s,
        (∀ j, |P i j x| ≤ C * h i x) ∧
        h i x ^ 2 ≤ (∑ j, fderiv ℝ (P i j) x (e i j x)) + C * (1 + h i x + H i x)) :
    InteriorLpBound l punc r 1 (fun i x => h i x ^ 2) := by
  intro s hs hsr
  obtain ⟨t,hst,htr⟩ := exists_between hsr
  have ht := hs.trans hst
  obtain ⟨C,hC,hb⟩ := hb t ht htr
  let ed i x j := (e i j x, fderiv ℝ (e i j) x)
  have hed : InteriorLpBound l punc r ∞ ed := .pi fun j => (he0 j).prod (he1 j)
  obtain ⟨M,hM⟩ := hed.sup t ht htr (he.mono fun i hi =>
    (continuousOn_pi.mpr fun j => (hi j).continuousOn.prodMk
      ((hi j).continuousOn_fderiv_of_isOpen (isOpen_region ..) le_rfl)).norm)
  have curr : ∀ᶠ i in l, ∃ q, Currents t q (fun _ => size C M)
      (fun x => h i x ^ 2) (fun x => force C M (H i x)) (fun _ => 0) := by
    filter_upwards [hP, he, hM, hb] with i hp he hM hb
    refine ⟨_, scalar_currents hC
      (fun j => (hp j).mono (punctured_sub punc htr.le))
      (fun j => (he j).mono (punctured_sub punc htr.le))
      ?_ (fun x hx => hb x (punctured_sub punc le_rfl hx))⟩
    intro x hx j
    exact max_le_iff.mp ((norm_le_pi_norm (ed i x) j).trans
      (hM x (punctured_sub punc le_rfl hx)))
  exact (interior_one sob hs hst curr (.const _)
    ((((UniformLpBound.const 1).add (hH t ht htr).norm).const_mul C).add (.const _))
    (.of_forall fun _ => LpBound.zero.trans (threshold_pos sob.nonneg).le)).1

end

end Yamabe.Uhlenbeck.Estimates.Hardy

end

end OAI
