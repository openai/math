module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelOverlap
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelHecke
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Thin patch volumes

The volume of a patch decays as an arbitrarily high inverse power
of its height, for sufficiently large matrix size. To see this, translate
by many integral unipotents; after rescaling, all these copies fit inside
a fixed compact, and the patch overlap theorem bounds their multiplicity.

This leads to a growth criterion for the Hecke averaging lemma: polynomial
growth of the function with respect to the patch heights suffices in the
stable range.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction

open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Operator


variable {n S : Type} [Fintype n] [Nonempty n] [DecidableEq n]
  [Fintype S] [Nonempty S]

variable {O : Subring (R S)} {M : ℕ}


namespace Scale

variable (d : Scale n)

def gap (i j : n) : Prop :=
  2 * d.e i ≤ d.top ∧ d.top < 2 * d.e j ∧ 2 * d.e i + d.top ≤ 2 * d.e j

instance (i j : n) : Decidable (d.gap i j) := by unfold gap; infer_instance

abbrev Edges := {a : n × n // d.gap a.1 a.2}

omit [DecidableEq n] in
lemma edges_card (h : 0 < d.top) : Fintype.card n ≤ 2 * Fintype.card d.Edges := by
  obtain ⟨i,hi⟩ := d.low
  obtain ⟨j,hj⟩ := d.high
  let f (p : Bool × d.Edges) := if p.1 then p.2.val.1 else p.2.val.2
  have s : Function.Surjective f := by
    intro k
    by_cases l : 2 * d.e k ≤ d.top
    · exact ⟨(true, ⟨(k,j),l, by dsimp; omega⟩), rfl⟩
    · exact ⟨(false, ⟨(i,k),by unfold gap; dsimp; omega⟩), rfl⟩
  simpa using Fintype.card_le_of_surjective f s

omit [Nonempty n] [DecidableEq n] in
lemma weight_gap {i j} (h : d.gap i j) : d.w i / d.w j * (2 ^ d.top) ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_one (d.pos j), w, w,
      show (4:ℝ) = 2 ^ 2 by norm_num, ←pow_mul, ←pow_mul, ←pow_add]
  exact pow_le_pow_right₀ (by norm_num) h.2.2

abbrev Choices := d.Edges → Fin (2 ^ d.top)

lemma choices_card {L : ℕ} (h : 2 * L ≤ Fintype.card n) :
    (2 ^ d.top)^L ≤ Fintype.card d.Choices := by
  rw [Fintype.card_fun, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos d.top with e | p
  · simp [e]
  · have := d.edges_card p
    exact Nat.pow_le_pow_right (by positivity) (by omega)

variable (S)

def nilp (a : d.Choices) : A n S :=
  .of fun i j ↦ if h : d.gap i j then (a ⟨(i,j),h⟩).val else 0

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma nilp_int (a : d.Choices) : d.nilp S a ∈ O.matrix := by
  intro i j
  unfold nilp
  rw [of_apply]
  split
  · exact natCast_mem O _
  · exact O.zero_mem

omit [Nonempty n] [DecidableEq n] [Fintype S] [Nonempty S] in
lemma nilp_nil (a : d.Choices) : d.nilp S a * d.nilp S a = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [nilp, of_apply, of_apply]
  split
  · rename_i h
    rw [dite_eq_right (fun g ↦ h.2.1.not_ge g.1), mul_zero]
  · rw [zero_mul]

omit [Nonempty n] [DecidableEq n] [Fintype S] in
lemma nilp_inj : Function.Injective (d.nilp S) := by
  intro a b e
  funext p
  rcases p with ⟨⟨i,j⟩,h⟩
  have eq := Matrix.ext_iff.mpr e i j
  rw [nilp,nilp,of_apply,of_apply,dite_eq_left h,dite_eq_left h] at eq
  inhabit S
  exact Fin.ext (by simpa using congrFun eq default)

omit [Nonempty S] in
lemma nilp_norm (a : d.Choices) :
    ‖(d.diag S).val * d.nilp S a * (d.diag S)⁻¹.val‖ ≤ Fintype.card n * (1:ℝ) := by
  apply bound_entry
  intro i j
  rw [mul_inv, diag_mul, smul_smul, mul_comm, ←div_eq_mul_inv, norm_smul,
    Real.norm_of_nonneg (div_pos (d.pos i) (d.pos j)).le, nilp, of_apply]
  split
  · rename_i h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_pos (d.pos i) (d.pos j)).le) (d.weight_gap h)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro s
    rw [Pi.natCast_apply, Complex.norm_natCast]
    exact_mod_cast (a ⟨(i,j),h⟩).isLt.le
  · simp

def unip (a : d.Choices) : G n S where
  val := 1 + d.nilp S a
  inv := 1 - d.nilp S a
  val_inv := by simp [mul_sub,add_mul,nilp_nil]
  inv_val := by simp [mul_add,sub_mul,nilp_nil]

omit [Nonempty n] [Fintype S] in
lemma unip_inj : Function.Injective (d.unip S) := by
  intro a b e
  have eq : 1 + d.nilp S a = 1 + d.nilp S b := congrArg Units.val e
  exact d.nilp_inj S (add_left_cancel eq)

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma unip_frame (a : d.Choices) : Frame O 1 (d.unip S a) := by
  apply frame_iff.mpr
  change Allowed O 1 _
  exact Allowed.of_int (O.matrix.add_mem O.matrix.one_mem (d.nilp_int S a))
    (O.matrix.sub_mem O.matrix.one_mem (d.nilp_int S a))

variable (n) in
omit [Nonempty S] in
lemma unip_compact : ∃ C : Set (G n S), IsCompact C ∧
    ∀ (d : Scale n) (a : d.Choices), scaled d d (d.unip S a) ∈ C := by
  let b := ‖(1 : A n S)‖ + Fintype.card n * (1:ℝ)
  obtain ⟨C,hC,c⟩ := bind_compact n S b b
  refine ⟨C,hC,fun d a ↦ c _ ?_ ?_⟩
  · rw [scaled, Units.val_mul, Units.val_mul, show (d.unip S a).val = _ + _ from rfl,
        mul_add, mul_one, add_mul, Units.mul_inv]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (d.nilp_norm S a))
  · rw [scaled_inv, scaled, Units.val_mul, Units.val_mul, show (d.unip S a)⁻¹.val = _ - _ from rfl,
        mul_sub, mul_one, sub_mul, Units.mul_inv]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (d.nilp_norm S a))

end Scale

open MeasureTheory
open scoped Pointwise ENNReal

variable {K : Set (G n S)}

lemma point_card (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ B : ℕ, ∀ g, {i : Index n O M | g ∈ patch K i}.encard ≤ B := by
  obtain ⟨B,b⟩ := neighbors_card h p hK
  refine ⟨B,fun g ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {i : Index n O M | g ∈ patch K i} with e|⟨i,hi⟩
  · simp [e]
  exact le_trans (Set.encard_mono <| fun j hj ↦ (show j ∈ neighbors K i from ⟨g,hi,hj⟩)) (b i)

lemma packing_bound {X I : Type*} [MeasurableSpace X] (μ : Measure X) [Fintype I]
    (s : I → Set X) (hs : ∀ i, MeasurableSet (s i)) {t : Set X} (ht : MeasurableSet t)
    (sub : ∀ i, s i ⊆ t) (m : ℝ≥0∞) (mass : ∀ i, μ (s i) = m)
    (B : ℕ) (mult : ∀ x, {i | x ∈ s i}.encard ≤ B) :
    Fintype.card I * m ≤ B * μ t := by
  classical
  calc
    Fintype.card I * m = ∫⁻ x, ∑ i, (s i).indicator (fun _ ↦ (1:ℝ≥0∞)) x ∂μ := by
      rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hs i))]
      simp [lintegral_indicator,hs,mass]
    _ ≤ ∫⁻ x, t.indicator (fun _ ↦ (B:ℝ≥0∞)) x ∂μ := lintegral_mono (fun x ↦ by
      by_cases hx : x ∈ t
      · have b := mult x
        rw [Set.encard_eq_coe_toFinset_card, Nat.cast_le] at b
        simpa [Set.indicator, hx] using b
      · have h (i) : x ∉ s i := fun e ↦ hx (sub i e)
        simp [Set.indicator,h])
    _ = _ := by simp [lintegral_indicator ht]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma continuous_shape (d : Scale n) : Continuous (shape (S := S) d) := by
  unfold shape
  fun_prop

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma patch_closed (hK : IsCompact K) (i : Index n O M) : IsClosed (patch K i) :=
  hK.isClosed.preimage ((continuous_shape _).comp (continuous_id.mul continuous_const))

section
variable [MeasurableSpace (G n S)] [BorelSpace (G n S)]
variable (μ : Measure (G n S)) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]

omit [Nonempty n] [Fintype S] [Nonempty S] [IsFiniteMeasureOnCompacts μ] in
lemma patch_mass (K : Set (G n S)) (i : Index n O M) :
    μ (patch K i) = μ (shape i.2 ⁻¹' K) := measure_preimage_mul_right μ i.1.val (shape i.2 ⁻¹' K)

theorem patch_decay (h : Good O) (hK : IsCompact K)
    {L : ℕ} (hL : 2 * L ≤ Fintype.card n) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ d : Scale n, (2 ^ d.top)^L * μ (shape d ⁻¹' K) ≤ C := by
  obtain ⟨P,hP,p⟩ := body_compact hK
  obtain ⟨Q,hQ,q⟩ := Scale.unip_compact n S
  obtain ⟨B,mult⟩ := point_card h (show 0 < 1 from Nat.zero_lt_one) hK
  refine ⟨B * μ (P * Q⁻¹), ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    ((hP.mul hQ.inv).measure_lt_top), fun d ↦ ?_⟩
  have card : ((2:ℝ≥0∞) ^ d.top)^L ≤ Fintype.card d.Choices := by exact_mod_cast d.choices_card hL
  rw [←measure_preimage_mul_right μ (d.diag S)⁻¹ (P * Q⁻¹)]
  let idx (a : d.Choices) : Index n O 1 := (⟨_,d.unip_frame S a⟩,d)
  have inj : Function.Injective idx := fun _ _ e ↦
    d.unip_inj S (congrArg (fun i : Index n O 1 ↦ i.1.val) e)
  refine le_trans (mul_le_mul_left card _)
    (packing_bound μ (fun a ↦ patch K (idx a))
      (fun a ↦ (patch_closed hK _).measurableSet)
      ((hP.mul hQ.inv).measurableSet.preimage (by fun_prop))
      ?_ _ (fun a ↦ patch_mass μ K (idx a)) _ ?_)
  · intro a g hg
    change body d g ∈ P * Q⁻¹
    have eq : body d g = body d (g * d.unip S a) * (scaled d d (d.unip S a))⁻¹ := by
      simp [body,scaled,mul_assoc]
    rw [eq]
    exact Set.mul_mem_mul (p _ _ hg) (Set.inv_mem_inv.mpr (q _ _))
  · intro g
    refine le_trans ?_ (mult g)
    exact Set.encard_le_encard_of_injOn (fun _ h ↦ h) inj.injOn

end

instance : Countable (Scale n) := Function.Injective.countable (f := Scale.e) (fun _ _ ↦ Scale.ext)

variable (n) in
omit [Nonempty n] in
lemma scales_sum : ∑' d : Scale n, (2:ℝ≥0∞)⁻¹ ^ d.top < ∞ := by
  let T := Σ k, n → Fin k
  let f (d : Scale n) : T :=
    ⟨d.top+1, fun i ↦ ⟨d.e i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ _))⟩⟩
  have inj : Function.Injective f := fun _ _ e ↦
    Scale.ext (congrArg (fun x : T ↦ fun i ↦ (x.2 i).val) e)
  have aux : ∑' x : T, (2:ℝ≥0∞)⁻¹ ^ x.1 < ∞ := by
    rw [ENNReal.tsum_sigma (fun k (_ : n → Fin k) ↦ 2⁻¹ ^ k)]
    refine lt_of_eq_of_lt ?_ (summable_pow_mul_geometric_of_norm_lt_one (Fintype.card n)
      (show ‖(2:ℝ)⁻¹‖ < 1 by norm_num)).tsum_ofReal_lt_top
    refine tsum_congr (fun k ↦ ?_)
    rw [tsum_fintype, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  calc
    _ = 2 * ∑' d, 2⁻¹ ^ (f d).1 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun d ↦ ?_
      change _ = 2 * 2⁻¹ ^ (d.top+1)
      rw [pow_succ', ←mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ < _ := ENNReal.mul_lt_top (by simp)
      ((ENNReal.tsum_comp_le_tsum_of_injective inj _).trans_lt aux)

section
variable [MeasurableSpace (G n S)] [BorelSpace (G n S)]
variable (μ : Measure (G n S)) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]

theorem volume_moment (h : Good O) (hK : IsCompact K)
    {m : ℕ} (size : 2 * (2*m+1) ≤ Fintype.card n) (v : Frames n O M) :
    ∑' d : Scale n, ENNReal.ofReal d.height ^ m * μ (patch K (v,d)) < ∞ := by
  obtain ⟨C,hC,b⟩ := patch_decay μ h hK size
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (scales_sum n) hC)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun d ↦ ?_
  have eq : ENNReal.ofReal d.height = (2^d.top)^2 := by
    rw [Scale.height, ENNReal.ofReal_pow (by norm_num), ←pow_mul, mul_comm, pow_mul]
    norm_num
  rw [patch_mass, eq, ←pow_mul, ←ENNReal.inv_pow]
  apply le_trans _ (mul_le_mul_right (b d) _)
  rw [pow_succ', mul_assoc, ← mul_assoc ((2 ^ d.top)⁻¹ : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

open Hecke

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma normalize [Countable (Gamma n O)] (r : G n S → ℝ≥0∞) (hr : Measurable r)
    (hs : ∀ g : G n S,
      (∑' γ : Gamma n O, r (g * incl n O γ)) ∈ Set.Ico 1 ∞) :
    ∃ w : G n S → ℝ≥0∞, Cutoff (incl n O) (Gamma n O) w ∧ w ≤ r := by
  let m (g) := ∑' γ : Gamma n O, r (g * incl n O γ)
  have hm : Measurable m := Measurable.tsum (fun _ ↦ hr.comp (by fun_prop))
  have per (g) (γ : Gamma n O) : m (g * incl n O γ) = m g := by
    simpa [mul_assoc, m] using
      (Equiv.mulLeft γ).tsum_eq (fun δ ↦ r (g * incl n O δ))
  refine ⟨fun g ↦ r g * (m g)⁻¹, ⟨hr.mul hm.inv, fun g ↦ ?_⟩, fun g ↦ ?_⟩
  · simp only [per, ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel (ne_of_gt (zero_lt_one.trans_le (hs g).1)) (hs g).2.ne
  · exact (mul_le_mul_right (ENNReal.inv_le_one.mpr (hs g).1) _).trans_eq (mul_one _)

def flag (K : Set (G n S)) (i : Index n O M) : G n S → ℝ≥0∞ :=
  (patch K i).indicator (fun _ ↦ 1)

omit [Nonempty n] [Fintype S] [Nonempty S] [MeasurableSpace (G n S)] [BorelSpace (G n S)] in
lemma flag_act (K : Set (G n S)) (v : Frames n O M) (d : Scale n)
    (g : G n S) (γ : Gamma n O) :
    flag K (v,d) (g * incl n O γ) = flag K (act γ v,d) g := by
  classical
  simp [flag,Set.indicator,patch,mul_assoc,act_val]
  rfl

omit [MeasurableSpace (G n S)] [BorelSpace (G n S)] in
lemma flag_sum (h : Good O) (p : 0 < M) (hK : IsCompact K)
    (g : G n S) (hg : ∃ i : Index n O M, g ∈ patch K i) :
    (∑' i : Index n O M, flag K i g) ∈ Set.Ico 1 ∞ := by
  obtain ⟨i,hi⟩ := hg
  constructor
  · apply le_trans _ (ENNReal.le_tsum i)
    simp [flag,hi]
  · obtain ⟨B,b⟩ := point_card h p hK
    have f := Set.finite_of_encard_le_coe (b g)
    rw [tsum_eq_sum (s := f.toFinset)]
    · apply ENNReal.sum_lt_top.mpr
      intro j hj
      have hj : g ∈ patch K j := f.mem_toFinset.mp hj
      simp [flag,hj]
    · intro j hj
      have : g ∉ patch K j := fun e ↦ hj (f.mem_toFinset.mpr e)
      simp [flag,this]

def raw (K : Set (G n S)) {D : Type} (rep : D → Frames n O M) (g : G n S) : ℝ≥0∞ :=
  ∑' i, ∑' d, flag K (rep i, d) g

lemma exists_cutoff (h : Good O) (p : 0 < M) (hK : IsCompact K)
    (cover : ∀ g, ∃ i : Index n O M, g ∈ patch K i) :
    ∃ (D : Type) (_ : Finite D) (rep : D → Frames n O M) (w : G n S → ℝ≥0∞),
      Cutoff (incl n O) (Gamma n O) w ∧ w ≤ raw K rep := by
  have := h.countable_gamma n
  obtain ⟨D,fin,rep,bij⟩ := h.reps n p
  refine ⟨D,fin,rep, normalize _ ?_ (fun g ↦ ?_)⟩
  · exact Measurable.tsum (fun _ ↦ Measurable.tsum fun _ ↦
      measurable_const.indicator (patch_closed hK _).measurableSet)
  let f (v : Frames n O M) := ∑' d, flag K (v,d) g
  unfold raw
  simp only [flag_act]
  rw [← ENNReal.tsum_prod]
  change (∑' x, f (Equiv.ofBijective _ bij x)) ∈ _
  rw [Equiv.tsum_eq,
    show (∑' v, f v) = ∑' i : Index n O M, flag K i g from ENNReal.tsum_prod.symm]
  exact flag_sum h p hK g (cover g)

lemma cutoff_integrable (h : Good O) (hK : IsCompact K)
    {D : Type} [Finite D] (rep : D → Frames n O M)
    {w : G n S → ℝ≥0∞} (mw : Measurable w) (hw : w ≤ raw K rep)
    {m : ℕ} (size : 2 * (2*m+1) ≤ Fintype.card n)
    (F : G n S → ℝ≥0∞) {B : ℝ≥0∞} (hB : B < ∞)
    (bound : ∀ i : Index n O M, ∀ g ∈ patch K i,
      F g ≤ B * ENNReal.ofReal i.2.height ^ m) :
    ∫⁻ g, F g ∂μ.withDensity w < ∞ := by
  let val (d : Scale n) := B * ENNReal.ofReal d.height ^ m
  let term (i : D) (d : Scale n) := (patch K (rep i,d)).indicator (fun _ ↦ val d)
  have mt (i d) : Measurable (term i d) :=
    measurable_const.indicator (patch_closed hK _).measurableSet
  have le (g) : w g * F g ≤ ∑' i, ∑' d, term i d g := by
    apply le_trans (mul_le_mul_left (hw g) _)
    rw [raw, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum (fun i ↦ ?_)
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum (fun d ↦ ?_)
    by_cases hg : g ∈ patch K (rep i,d)
    · simpa [flag,term,hg,val] using bound (rep i,d) g hg
    · simp [flag,hg]
  refine lt_of_le_of_lt ((lintegral_withDensity_le_lintegral_mul μ mw F).trans
    (lintegral_mono (g := fun g ↦ ∑' i, ∑' d, term i d g) le)) ?_
  let := Fintype.ofFinite D
  rw [lintegral_tsum (fun i ↦ (Measurable.tsum (mt i)).aemeasurable), tsum_fintype]
  refine ENNReal.sum_lt_top.mpr (fun i _ ↦ ?_)
  rw [lintegral_tsum (fun d ↦ (mt i d).aemeasurable)]
  refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top hB (volume_moment μ h hK size (rep i)))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  unfold term val
  rw [lintegral_indicator (patch_closed hK _).measurableSet, setLIntegral_const, mul_assoc]

end

open Hecke

omit [Nonempty n] [Nonempty S] in
lemma lc : LocallyCompactSpace (G n S) := Units.isOpenEmbedding_val.locallyCompactSpace

omit [Nonempty n] [Nonempty S] in
lemma second_countable : SecondCountableTopology (G n S) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

local instance : IsTopologicalGroup (G n S) :=
  inferInstanceAs (IsTopologicalGroup (A n S)ˣ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Constant in the closure of Hecke averages from polynomial patch growth. -/
theorem patch_averaging (h : Good O) (p : 0 < M) (hK : IsCompact K)
    (cover : ∀ g, ∃ i : Index n O M, g ∈ patch K i)
    {m : ℕ} (size : 2 * (2*m+1) ≤ Fintype.card n)
    (f : C(G n S, E)) (per : Periodic (incl n O) (Gamma n O) f)
    {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ i : Index n O M, ∀ g ∈ patch K i, ‖f g‖ ≤ B * i.2.height ^ m) :
    ∃ y : E, ContinuousMap.const _ y ∈
      closure (Set.range fun C : Correspondence (Gamma n O) ↦ C.av (incl n O) f) := by
  have : LocallyCompactSpace (G n S) := lc
  have : SecondCountableTopology (G n S) := second_countable
  have := h.countable_gamma n
  borelize (G n S)
  let μ : Measure (G n S) := Measure.haar.inv
  have hn : μ ≠ 0 := NeZero.ne _
  obtain ⟨D,fin,rep,w,c,l⟩ := exists_cutoff h p hK cover
  have : IsFiniteMeasure (μ.withDensity w) := by
    have a := cutoff_integrable μ h hK rep c.measurable l
      (m := 0) (by omega) (fun _ ↦ 1) ENNReal.one_lt_top (by simp)
    exact ⟨by simpa using a⟩
  refine constant_in_closure _ (h.dense n) h.hecke (c.ne_zero μ hn)
    (c.stationary μ) f per (fun L hL ↦ ?_)
  obtain ⟨C,hC,b⟩ := height_bound h p hK hL
  refine cutoff_integrable μ h hK rep c.measurable l size _
    (B := ENNReal.ofReal (B*C^m)) ENNReal.ofReal_lt_top (fun i g hi ↦ iSup₂_le fun y hy ↦ ?_)
  obtain ⟨j,hj⟩ := cover (y*g)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow i.2.height_pos.le, ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← mul_pow]
  exact ENNReal.ofReal_le_ofReal ((bound j _ hj).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ j.2.height_pos.le (b i j g hi y hy hj) _) hB))

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction
