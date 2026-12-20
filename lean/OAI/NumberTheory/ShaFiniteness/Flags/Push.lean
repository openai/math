module

public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

/-!
# Operations on flags induced by operations on cuts

`Push` maps preserve shifts and scaling, and `dist²`, `d1` and `call` have the
same Lipschitz factor as cut lengths. `Grade` maps also preserve marginal laws
up to that factor. `Embed` maps are homotheties of the cones.

Operations of the type `cone of flags X → ...` work with arbitrary given
flags presentations. When applying a lemma to canonical flag types `F L`, one
may need to provide parameters `(Y := F L)` etc explicitly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {X Y Z : Type*} [Flags X] [Flags Y] [Flags Z]
variable {c d : ℝ}

namespace Push

section
variable {f : L → M} {g : M → N}

theorem id : Push 1 (id : L → L) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_le _ _ := (one_mul _).symm.le

lemma comp (q : Push d g) (p : Push c f) : Push (d * c) (g ∘ f) where
  nonneg := mul_nonneg q.nonneg p.nonneg
  bot := by rw [Function.comp_apply, p.bot, q.bot]
  top := by rw [Function.comp_apply, p.top, q.top]
  gap_le _ _ := by
    rw [mul_assoc]
    exact (q.gap_le ..).trans (mul_le_mul_of_nonneg_left (p.gap_le ..) q.nonneg)

lemma weaken (p : Push c f) (h : c ≤ d) : Push d f where
  nonneg := p.nonneg.trans h
  bot := p.bot
  top := p.top
  gap_le _ _ := (p.gap_le ..).trans (mul_le_mul_of_nonneg_right h (gap_nonneg ..))

variable (p : Push c f)
include p

lemma mono : Monotone f := by
  intro U V h
  have k := p.gap_le U V
  rw [gap_of_le h, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

lemma dist_le (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)

lemma len_le (U : L) : len (f U) ≤ c * len U := by simpa [p.bot] using p.dist_le U ⊥

lemma total_le : total M ≤ c * total L := by simpa [p.top] using p.len_le ⊤

lemma lipschitz : LipschitzWith ⟨c, p.nonneg⟩ f := .of_dist_le_mul p.dist_le

lemma continuous : Continuous f := p.lipschitz.continuous

lemma abs_tail_le (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top] using p.dist_le (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using p.len_le (u t)

lemma isFil {u : ℝ → L} (h : IsFil u) : IsFil fun t => f (u t) := by
  have a : Antitone (fun t => f (u t)) := p.mono.comp_antitone h.anti
  refine ⟨a, fun t => p.continuous.continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (p.abs_tail_le ..) (abs_nonneg _)

end

variable {f : Obj X → Obj Y} (p : Push c f)
include p

lemma cut_push (x : X) (t : ℝ) : cut (push f x : Y) t = f (cut x t) :=
  congrFun (cut_assemble (p.isFil (isFil_cut x))) t

lemma push_mono : Monotone (push f : X → Y) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [p.cut_push, p.cut_push]
  exact p.mono (cut_mono h t)

lemma push_zero : push f (0 : X) = (0 : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_zero, cut_zero]
  split
  · exact p.top
  · exact p.bot

lemma push_shift (x : X) (s : ℝ) : push f (shift x s) = shift (push f x : Y) s := by
  refine cut_ext fun t => ?_
  rw [cut_shift, p.cut_push, p.cut_push, cut_shift]

lemma push_anchor (s : ℝ) : push f (anchor s : X) = (anchor s : Y) := by
  rw [anchor, anchor, p.push_shift, p.push_zero]

lemma push_ind (U : Obj X) : push f (ind U : X) = (ind (f U) : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_ind, cut_ind, apply_ite f, apply_ite f, p.top, p.bot]

lemma push_dil (s : ℝ) (x : X) : push f (dil s x) = dil s (push f x : Y) := by
  rcases le_or_gt s 0 with h|h
  · rw [dil_nonpos h, dil_nonpos h, p.push_zero]
  · refine cut_ext fun t => ?_
    rw [cut_dil h, p.cut_push, p.cut_push, cut_dil h]

lemma push_clip (x : X) (a b : ℝ) : push f (clip x a b) = clip (push f x : Y) a b := by
  refine cut_ext fun t => ?_
  rw [cut_clip, p.cut_push, p.cut_push, cut_clip, apply_ite f, apply_ite f, p.top, p.bot]

lemma gap_push_le (x y : X) : gap (push f x : Y) (push f y) ≤ c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  refine integral_mono (integrable_gap_cut ..) ((integrable_gap_cut ..).const_mul _) fun t => ?_
  rw [p.cut_push, p.cut_push]
  exact p.gap_le ..

lemma d1_push_le (x y : X) : d1 (push f x : Y) (push f y) ≤ c * d1 x y := by
  rw [d1, d1, mul_add]
  exact add_le_add (p.gap_push_le ..) (p.gap_push_le ..)

lemma call_push_le (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s ≤ c * call x y s := by
  rw [call, ← p.push_shift]
  exact p.gap_push_le ..

lemma dist_push_sq_le (x y : X) : dist (push f x : Y) (push f y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, area, area, mul_left_comm c, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).const_mul _
  · intro t
    dsimp only
    rw [mul_add]
    exact add_le_add (p.call_push_le ..) (p.call_push_le ..)

lemma size_push_sq_le (x : X) : size (push f x : Y) ^ 2 ≤ c * size x ^ 2 := by
  simpa only [size, p.push_zero] using p.dist_push_sq_le x 0

lemma lipschitz_push : LipschitzWith (Real.sqrt c).toNNReal (push f : X → Y) := by
  refine .of_dist_le_mul fun x y => (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt p.nonneg]
  exact p.dist_push_sq_le ..

lemma continuous_push : Continuous (push f : X → Y) :=
  p.lipschitz_push.continuous

lemma push_comp {g : Obj Y → Obj Z} (q : Push d g) (x : X) :
    push (g ∘ f) x = (push g (push f x : Y) : Z) := by
  refine cut_ext fun t => ?_
  rw [(q.comp p).cut_push, q.cut_push, p.cut_push]
  rfl

end Push

lemma push_id (x : X) : push id x = x :=
  cut_ext fun _ => Push.id.cut_push ..

lemma chord_defect {A B : Type*} [Cat A] [Cat B] {f : A → B}
    (h : ∀ x y, dist (f x) (f y) ^ 2 ≤ c * dist x y ^ 2) (x y : A) (t : I) :
    dist (f (chord x y t)) (chord (f x) (f y) t) ^ 2 ≤
      (1 - t) * t * (c * dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
  refine (cn ..).trans ((sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h ..) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (h ..) t.2.1)) le_rfl).trans_eq ?_)
  rw [dist_chord_left, dist_chord_right]
  ring

lemma Push.push_chord {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t := by
  have k := chord_defect p.dist_push_sq_le x y t
  rw [h, sub_self, mul_zero] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

lemma Push.push_cadd {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) := by
  rw [cadd_eq, cadd_eq, p.push_dil, p.push_chord h]

namespace Grade

section
variable {f : L → M} (p : Grade c f)
include p

lemma bot : f ⊥ = ⊥ := len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma total_eq : total M = c * total L := by simpa [p.top] using p.len_eq ⊤

lemma toPush : Push c f where
  nonneg := p.nonneg
  bot := p.bot
  top := p.top
  gap_le U V := by
    rw [gap, gap, mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma comp {g : N → L} (q : Grade d g) : Grade (c * d) (f ∘ g) where
  nonneg := mul_nonneg p.nonneg q.nonneg
  top := by rw [Function.comp_apply, q.top, p.top]
  mono := p.mono.comp q.mono
  len_eq _ := by rw [Function.comp_apply, p.len_eq, q.len_eq, mul_assoc]

end

end Grade

section Law
variable {x y : X} {z w : Y}

lemma tail_displ' (x : X) (t : ℝ) :
    displ 0 x (Set.Ici t) = ENNReal.ofReal (len (cut x t)) := by
  rw [← tail_displ, ofReal_measureReal]

lemma marginal_scale (hc : 0 ≤ c)
    (h : ∀ t, len (cut z t) = c * len (cut x t)) :
    displ 0 z = ENNReal.ofReal c • displ 0 x := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_displ', Measure.smul_apply, tail_displ', h, ENNReal.ofReal_mul hc, smul_eq_mul]

instance finite_smul_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

lemma displ_scale_of_call (hc : 0 ≤ c)
    (h : ∀ t, call z w t = c * call x y t) :
    displ z w = ENNReal.ofReal c • displ x y := by
  refine displ_unique ((displ_int ..).smul_measure ENNReal.ofReal_ne_top) ?_
  intro t
  rw [h, ← displ_call, strike, strike, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hc]

lemma dist_sq_of_displ (hc : 0 ≤ c)
    (h : displ z w = ENNReal.ofReal c • displ x y) :
    dist z w ^ 2 = c * dist x y ^ 2 := by
  rw [← displ_second (bt_tight _) (bt_tight _), h, integral_smul_measure,
    displ_second (bt_tight _) (bt_tight _), smul_eq_mul, ENNReal.toReal_ofReal hc]

end Law

namespace Grade

variable {f : Obj X → Obj Y} (p : Grade c f)
include p

lemma rate_eq : rate Y = c * rate X := by rw [← total_obj, ← total_obj]; exact p.total_eq

lemma marginal_push (x : X) :
    displ 0 (push f x : Y) = ENNReal.ofReal c • displ 0 x :=
  marginal_scale p.nonneg fun t => by rw [p.toPush.cut_push, p.len_eq]

lemma len_push (x : X) : len (push f x : Y) = c * len x := by
  have h := @LawTheory.displ_mean Y inferInstance inferInstance 0 (push f x : Y)
  rw [p.marginal_push, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal p.nonneg, displ_mean,
    len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

lemma size_push_sq (x : X) : size (push f x : Y) ^ 2 = c * size x ^ 2 := by
  rw [size, size, dist_comm, dist_comm x]
  exact dist_sq_of_displ p.nonneg (p.marginal_push x)

lemma le_pair_push (x y : X) :
    c * pair x y ≤ pair (push f x : Y) (push f y) := by
  rw [pair, pair, p.size_push_sq, p.size_push_sq, ← mul_div_assoc, mul_sub, mul_add]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (p.toPush.dist_push_sq_le ..)) (by norm_num)

lemma displ_push_of_dist {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y := by
  refine (strike_dominance (displ_sq ..) ((displ_sq ..).smul_measure ENNReal.ofReal_ne_top)
    ?_ ?_ ?_).resolve_right ?_
  · rw [displ_mass, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal p.nonneg, ← measureReal_def,
      displ_mass, p.rate_eq]
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_mean, displ_mean, p.len_push, p.len_push, mul_sub]
  · intro t
    rw [displ_call, strike, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal p.nonneg, ← strike, displ_call]
    exact p.toPush.call_push_le ..
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_area, displ_area, area_bt, area_bt, h]
    exact lt_irrefl _

end Grade

namespace Embed

lemma id : Embed 1 (id : L → L) where
  nonneg := zero_le_one
  top := rfl
  mono := monotone_id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

section
variable {f : L → M} (p : Embed c f)
include p

lemma toPush : Push c f := p.toGrade.toPush

lemma comp {g : N → L} (q : Embed d g) : Embed (c * d) (f ∘ g) where
  toGrade := p.toGrade.comp q.toGrade
  inf _ _ := by simp [q.inf, p.inf]

lemma gap_eq (U V : L) : gap (f U) (f V) = c * gap U V := by
  rw [gap, gap, ← p.inf, p.len_eq, p.len_eq, mul_sub]

lemma dist_eq (U V : L) : dist (f U) (f V) = c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, p.gap_eq, p.gap_eq, mul_add]

lemma sup (U V : L) : f (U ⊔ V) = f U ⊔ f V := by
  symm
  refine eq_of_len_eq (sup_le (p.mono le_sup_left) (p.mono le_sup_right)) ?_
  have h := p.gap_eq U V
  rw [gap_eq_sup, gap_eq_sup, mul_sub, ← p.len_eq, ← p.len_eq] at h
  exact sub_left_inj.mp h

lemma injective (h : 0 < c) : Function.Injective f := by
  intro x y e
  have k := p.dist_eq x y
  rw [e, dist_self] at k
  exact dist_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left h.ne')

end

variable {f : Obj X → Obj Y} (p : Embed c f)
include p

lemma gap_push (x y : X) :
    gap (push f x : Y) (push f y) = c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  simp_rw [p.toPush.cut_push, p.gap_eq]

lemma call_push (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s = c * call x y s := by
  rw [call, ← p.toPush.push_shift, p.gap_push, call]

lemma displ_push (x y : X) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y :=
  displ_scale_of_call p.nonneg (p.call_push x y)

lemma dist_push_sq (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 :=
  dist_sq_of_displ p.nonneg (p.displ_push x y)

lemma pair_push (x y : X) :
    pair (push f x : Y) (push f y) = c * pair x y := by
  rw [pair, pair, p.dist_push_sq, p.toGrade.size_push_sq, p.toGrade.size_push_sq,
    ← mul_div_assoc, mul_sub, mul_add]

lemma push_chord (x y : X) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t :=
  p.toPush.push_chord (p.dist_push_sq ..) t

lemma push_cadd (x y : X) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) :=
  p.toPush.push_cadd (p.dist_push_sq ..)

lemma push_inf (x y : X) :
    push f (x ⊓ y) = (push f x : Y) ⊓ push f y := by
  apply cut_ext; intro t
  rw [cut_inf, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_inf, p.inf]

lemma push_sup (x y : X) :
    push f (x ⊔ y) = (push f x : Y) ⊔ push f y := by
  apply cut_ext; intro t
  rw [cut_sup, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_sup, p.sup]

end Embed

namespace RIso

lemma embed (e : RIso L M) : Embed 1 e where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  mono := e.toOrderIso.monotone
  len_eq x := (e.len_eq x).trans (one_mul _).symm
  inf := e.toOrderIso.map_inf

lemma toPush (e : RIso L M) : Push 1 e := e.embed.toPush

@[simp] lemma trans_apply (e : RIso L M) (f : RIso M N) (x : L) :
    e.trans f x = f (e x) := rfl

@[simp] lemma one_apply (x : L) : (1 : RIso L L) x = x := rfl

@[simp] lemma mul_apply (e f : RIso L L) (x : L) : (e * f) x = e (f x) := rfl

@[simp] lemma symm_apply_apply (e : RIso L M) (x : L) : e.symm (e x) = x :=
  e.toOrderIso.symm_apply_apply _

@[simp] lemma apply_symm_apply (e : RIso L M) (x : M) : e (e.symm x) = x :=
  e.toOrderIso.apply_symm_apply _

@[simp] lemma inv_apply_apply (e : RIso L L) (x : L) : e⁻¹ (e x) = x :=
  e.toOrderIso.symm_apply_apply _

@[simp] lemma apply_inv_apply (e : RIso L L) (x : L) : e (e⁻¹ x) = x :=
  e.toOrderIso.apply_symm_apply _

variable (e : RIso (Obj X) (Obj Y))

lemma isometry_push : Isometry (push e : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [e.embed.dist_push_sq, one_mul]

lemma symm_push_push (x : X) : push e.symm (push e x : Y) = x := by
  apply cut_ext; intro t
  rw [e.symm.toPush.cut_push, e.toPush.cut_push, e.symm_apply_apply]

lemma push_symm_push (y : Y) : push e (push e.symm y : X) = y :=
  e.symm.symm_push_push y

end RIso
end OAI.NumberTheory.ShaFiniteness
