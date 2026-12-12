import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.Instances.Sphere
import OAI.Topology.HermitianLine.Homotopy

/-!
Suspension and winding number describe compactly supported classes on the circle and the plane.
-/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

open scoped NNReal

def expNeg (t : ℝ) : ℝ≥0 := ⟨Real.exp (-t), (Real.exp_pos _).le⟩

theorem expNeg_pos (t) : 0 < expNeg t := Real.exp_pos _

theorem range_expNeg : range expNeg = Ioi 0 := by
  ext r
  exact ⟨by rintro ⟨t,rfl⟩; exact expNeg_pos _,
    fun h => ⟨-Real.log r, Subtype.ext (by
      change Real.exp (- - _) = _
      rw [neg_neg, Real.exp_log (show 0 < (r : ℝ) from h)];rfl)⟩⟩

theorem expNeg_open : IsOpenEmbedding expNeg := by
  constructor
  · exact IsEmbedding.of_comp (by unfold expNeg; fun_prop)
      continuous_subtype_val
      (Real.isOpenEmbedding_exp.comp (Homeomorph.neg ℝ).isOpenEmbedding).isEmbedding
  · rw [range_expNeg]; exact isOpen_Ioi

theorem expNeg_pair :
    OpenClosedPair (Prod.map expNeg id) (Prod.mk (0 : ℝ≥0) : X → ℝ≥0 × X) := by
  refine ⟨expNeg_open.prodMap .id, slice_closed 0, ?_⟩
  ext ⟨r, x⟩
  constructor
  · rintro ⟨⟨t, y⟩, h⟩ ⟨z, g⟩
    exact (expNeg_pos t).ne' (congrArg Prod.fst (h.trans g.symm))
  · intro h
    have hr : r ∈ range expNeg := by
      rw [range_expNeg]
      exact pos_iff_ne_zero.mpr (fun e => h ⟨x, Prod.ext e.symm rfl⟩)
    obtain ⟨t, rfl⟩ := hr
    exact ⟨(t, x), rfl⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]

def suspend (hn : n < 2) :
    Hc X n ≃+ Hc (ℝ × X) (n+1) :=
  AddEquiv.ofBijective (expNeg_pair.delta hn)
    (expNeg_pair.delta_bijective hn (ray_prod n) (ray_prod _))

theorem real_zero : Subsingleton (Hc (ℝ × X) 0) :=
  ⟨fun _ _ => push_injective_zero expNeg_pair.openEmbedding ((ray_prod 0).allEq _ _)⟩

variable [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem suspend_pull (hn : n < 2) (hf : IsProperMap f) (x : Hc Y n) :
    suspend hn (pull hf n x) =
      pull (isProperMap_id.prodMap hf) _ (suspend hn x) :=
  (expNeg_pair.pull_delta expNeg_pair hn _ (isProperMap_id.prodMap hf) hf rfl rfl x).symm

theorem suspend_push (hn : n < 2) (hf : IsOpenEmbedding f) (x : Hc X n) :
    suspend hn (push hf n x) =
      push (IsOpenEmbedding.id.prodMap hf) _ (suspend hn x) :=
  (expNeg_pair.push_delta expNeg_pair hn _ (IsOpenEmbedding.id.prodMap hf) hf rfl rfl x).symm

def step (u : X → Circle) (z : ℝ × X) :=
  if 0 ≤ z.1 then u z.2 else 1

theorem IsPhase.step_lineClass {u : X → Circle} {x : Hc X 1} (h : IsPhase u x) :
    IsLineClass (Line.of (step u)) (suspend (by decide : 1 < 2) x) := by
  let b (z : ℝ≥0 × X) := if z.1 ≤ 1 then u z.2 else 1
  have ht : b =ᶠ[cocompact _] 1 := by
    obtain ⟨k, hk, s⟩ := mem_cocompact.mp h.tail
    apply tail_of ((isCompact_Icc (a := 0) (b := (1 : ℝ≥0))).prod hk)
    intro z hz
    by_cases le : z.1 ≤ 1
    · exact (ite_eq_left le).trans (s (fun h => hz ⟨⟨zero_le, le⟩, h⟩))
    · exact ite_eq_right le
  have hc (a : X) : ∀ᶠ t in 𝓝 (0, a), ContinuousAt b t := by
    have o : IsOpen {z : ℝ≥0 × X | z.1 < 1} := isOpen_lt continuous_fst continuous_const
    filter_upwards [o.mem_nhds (show (0 : ℝ≥0) < 1 from zero_lt_one)] with z hz
    apply (h.continuous.comp continuous_snd).continuousAt.congr
    filter_upwards [o.mem_nhds hz] with y hy
    exact (ite_eq_left (show y.1 < 1 from hy).le).symm

  have e : step u = b ∘ Prod.map expNeg id := by
    funext z
    have le : expNeg z.1 ≤ 1 ↔ 0 ≤ z.1 := by
      change Real.exp (-z.1) ≤ 1 ↔ _
      simp
    simp [step, b, le]
  rw [e]
  apply expNeg_pair.delta_phase ht hc
  rw [show b ∘ Prod.mk 0 = u from funext fun _ => ite_eq_left zero_le]
  exact h

def cutoff (r : ℝ≥0) : ℝ := min 1 (max 0 (2 - (r : ℝ)))

theorem cutoff_pos {r : ℝ≥0} (h : (r : ℝ) ≤ 1) : cutoff r = 1 :=
  min_eq_left (le_trans (by linarith) (le_max_right ..))

theorem cutoff_neg {r : ℝ≥0} (h : 2 ≤ (r : ℝ)) : cutoff r = 0 := by
  rw [cutoff, max_eq_left (by linarith), min_eq_right zero_le_one]

def ramp (t : ℝ) := cutoff (expNeg t)

theorem ramp_continuous : Continuous ramp :=
  (show Continuous cutoff by unfold cutoff; fun_prop).comp expNeg_open.continuous

theorem ramp_top : ramp =ᶠ[atTop] 1 := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact cutoff_pos (show Real.exp (-t) ≤ 1 by simp [ht])

theorem ramp_bot : ramp =ᶠ[atBot] 0 := by
  filter_upwards [(Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).eventually
    (eventually_ge_atTop 2)] with t ht
  exact cutoff_neg ht

def suspendedInteger (x : Hc X 0) (z : ℝ × X) := ramp z.1 * tau (number x z.2)

theorem suspendedInteger_phase (x : Hc X 0) :
    IsPhase (Circle.exp ∘ suspendedInteger x) (suspend (by decide : 0 < 2) x) := by
  let a (z : ℝ≥0 × X) := cutoff z.1 * tau (number x z.2)
  have ct := (number_spec x).continuous
  have ca : Continuous a :=
    ((show Continuous cutoff by unfold cutoff; fun_prop).comp continuous_fst).mul
      (continuous_of_discreteTopology.comp (ct.comp continuous_snd))

  have ht : a =ᶠ[cocompact _] 0 := by
    obtain ⟨k, hk, hs⟩ := mem_cocompact.mp (number_spec x).tail
    apply tail_of ((isCompact_Icc (a := 0) (b := (2 : ℝ≥0))).prod hk)
    intro z hz
    by_cases h : z.2 ∈ k
    · have hr : 2 ≤ z.1 :=
        (lt_of_not_ge (fun hh => hz ⟨⟨zero_le, hh⟩, h⟩)).le
      simp [a, cutoff_neg (r := z.1) (by exact_mod_cast hr)]
    · simp [a, show number x z.2 = 0 from hs h]
  refine expNeg_pair.delta_number x ca ht ?_
  intro b
  filter_upwards [continuous_fst.continuousAt (gt_mem_nhds (show (0 : ℝ≥0) < 1 from zero_lt_one)),
    (ct.comp continuous_snd).continuousAt (show {number x b} ∈ 𝓝 (number x b) by simp)] with z hz e
  change z.1 < 1 at hz
  change number x z.2 = number x b at e
  simp [a, e, cutoff_pos (r := z.1) hz.le]

/-- Degree along the line orientation. -/
def degree : Hc ℝ 1 ≃+ ℤ :=
  (homeomorphEquiv (Homeomorph.prodPUnit ℝ).symm 1).trans
    ((suspend (X := Unit) (by decide : 0 < 2)).symm.trans (atPoint ()))

theorem degree_ramp (x : Hc ℝ 1) :
    IsPhase (fun t => Circle.exp (ramp t * tau (degree x))) x := by
  let y := (suspend (X := Unit) (by decide : 0 < 2)).symm
    (homeomorphEquiv (Homeomorph.prodPUnit ℝ).symm 1 x)
  have h := (suspendedInteger_phase y).pull
    ((Homeomorph.prodPUnit ℝ).symm.isProperMap)
  rw [show suspend _ y = _ from AddEquiv.apply_symm_apply _ _,
      tr_eq_push, pull_push] at h
  exact h

theorem IsPhase.degree_log {u : ℝ → Circle} {x : Hc ℝ 1} (h : IsPhase u x) :
    ∃ b : ℝ → ℝ, Continuous b ∧ Circle.exp ∘ b = u ∧
      b =ᶠ[atBot] 0 ∧ b =ᶠ[atTop] (fun _ => tau (degree x)) := by
  obtain ⟨a, ha, ht, he⟩ := (h.div (degree_ramp x)).eq_zero.mp (sub_self x)
  refine ⟨fun t => a t + ramp t * tau (degree x), ha.add (ramp_continuous.mul continuous_const),
    ?_, ?_, ?_⟩

  · funext t
    rw [comp_apply, Circle.exp_add, show Circle.exp (a t) = _ from congrFun he t]
    exact div_mul_cancel _ _
  · filter_upwards [ht.filter_mono atBot_le_cocompact, ramp_bot] with t h e
    simp [h, e]
  · filter_upwards [ht.filter_mono atTop_le_cocompact, ramp_top] with t h e
    simp [h, e]

theorem IsPhase.degree_eq {u : ℝ → Circle} {x : Hc ℝ 1} (h : IsPhase u x)
    {b : ℝ → ℝ} (hb : Continuous b) (he : Circle.exp ∘ b = u)
    (h₀ : b =ᶠ[atBot] 0) {z : ℤ} (h₁ : b =ᶠ[atTop] (fun _ => tau z)) :
    degree x = z := by
  obtain ⟨a, ha, e, bot, top⟩ := h.degree_log
  obtain ⟨t, ht⟩ := (bot.trans h₀.symm).exists
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq ha hb (e.trans he.symm) t ht
  subst a
  obtain ⟨_, g⟩ := (top.symm.trans h₁).exists
  exact tau_injective g

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem proper_verticalLine (p : X) : IsProperMap (fun t : ℝ => (t, p)) :=
  (Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl)
    continuous_fst (continuous_id.prodMk continuous_const)).isProperMap

theorem degree_suspend (x : Hc X 0) (p : X) :
    degree (pull (proper_verticalLine p) 1 (suspend (by decide : 0 < 2) x)) = number x p := by
  apply ((suspendedInteger_phase x).pull (proper_verticalLine p)).degree_eq
    (ramp_continuous.mul (continuous_const (y := tau (number x p)))) rfl
  · exact ramp_bot.mono fun _ h => by simp [h]
  · exact ramp_top.mono fun _ h => by simp [h]

theorem string_ext {x y : Hc (ℝ × X) 1}
    (h : ∀ p, pull (proper_verticalLine p) 1 x = pull (proper_verticalLine p) 1 y) : x = y := by
  obtain ⟨x, rfl⟩ := (suspend (by decide : 0 < 2)).surjective x
  obtain ⟨y, rfl⟩ := (suspend (by decide : 0 < 2)).surjective y
  exact congrArg _ (number_injective (funext fun p =>
    by rw [← degree_suspend, ← degree_suspend, h]))

theorem degree_reflect (x : Hc ℝ 1) :
    pull (Homeomorph.neg ℝ).isProperMap 1 x = -x := by
  apply degree.injective
  rw [map_neg]
  obtain ⟨u, hu, h, rfl⟩ := phase_surj x
  let z := degree (phase u hu h)
  obtain ⟨a, ha, e, bot, top⟩ := (phase_spec u hu h).degree_log

  apply ((phase_spec u hu h).pull (Homeomorph.neg ℝ).isProperMap).degree_eq
    (b := fun t => a (-t) - tau z) (by fun_prop)
  · funext t
    rw [comp_apply, Circle.exp_sub, exp_tau, div_one]
    exact congrFun e (-t)
  · exact (tendsto_neg_atBot_atTop.eventually top).mono fun _ h => sub_eq_zero.mpr h
  · exact (tendsto_neg_atTop_atBot.eventually bot).mono fun _ h => by
      rw [map_neg]
      simp [h, z]

def mirror (X : Type) [TopologicalSpace X] : ℝ × X ≃ₜ ℝ × X :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl X)

theorem mirror_pull (x : Hc (ℝ × X) n) :
    pull (mirror X).isProperMap n x = -x := by
  match n with
  | 0 => exact real_zero.allEq _ _
  | _+3 => exact vanishes_above_two.allEq _ _
  | 1 =>
    refine string_ext (fun p => ?_)
    rw [map_neg, ← degree_reflect, ← pull_comp, ← pull_comp]
    rfl
  | 2 =>
    obtain ⟨y, rfl⟩ := (suspend (by decide : 1 < 2)).surjective x
    obtain ⟨u, hu, h, rfl⟩ := phase_surj y
    have pos := (phase_spec u hu h).step_lineClass
    have neg := pos.pull (mirror X).isProperMap
    rw [Line.pull_of (mirror X).continuous] at neg
    rw [eq_neg_iff_add_eq_zero]
    apply (neg.mul pos).eq_zero.mpr
    rw [← map_mul]

    let b := step u ∘ mirror X * step u
    have sec := (Line.has_of b).div (Line.has_one.mpr (hu.comp continuous_snd))
    rw [div_one] at sec
    refine ⟨_, sec, ?_⟩
    obtain ⟨k, hk, s⟩ := mem_cocompact.mp h
    apply tail_of ((isCompact_singleton (x := (0 : ℝ))).prod hk)
    rintro ⟨t, a⟩ hz
    apply div_eq_one.mpr
    change step u (-t, a) * step u (t, a) = u a
    rcases lt_trichotomy t 0 with ht|ht|ht
    · simp [step, ht.le, not_le.mpr ht]
    · have : u a = 1 := s (fun h => hz ⟨ht, h⟩)
      simp [step, this]
    · simp [step, ht.le, not_le.mpr ht]

theorem mirror_push (x : Hc (ℝ × X) n) :
    push (mirror X).isOpenEmbedding n x = -x := by
  rw [eq_neg_iff_add_eq_zero]
  have h := pull_push (mirror X).isOpenEmbedding (mirror X).isProperMap x
  rw [mirror_pull] at h
  exact (congrArg (push (mirror X).isOpenEmbedding n x + ·) h.symm).trans (add_neg_cancel _)

theorem skew_mono {T : Type} [TopologicalSpace T] {k : T × ℝ → ℝ}
    (ck : Continuous k) (hk : ∀ t, StrictMono (fun r => k (t, r))) :
    IsOpenEmbedding (fun z => (z.1, k z)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_fst.prodMk ck)
  · rintro ⟨t, x⟩ ⟨s, y⟩ h
    have e : t = s := congrArg Prod.fst h
    subst s
    exact Prod.ext rfl ((hk t).injective (congrArg Prod.snd h))
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨t, x⟩ w hw
  obtain ⟨u, hu, v, hv, uv⟩ := mem_nhds_prod_iff.mp (mem_map.mp hw)
  obtain ⟨a, b, -, hx, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hv
  have bx := mem_interior_iff_mem_nhds.mpr hx
  rw [interior_Icc] at bx
  have c (r : ℝ) : Continuous (fun z : T × ℝ => k (z.1,r)) := by fun_prop
  filter_upwards [continuous_fst.continuousAt hu,
    (isOpen_lt (c a) continuous_snd).mem_nhds (hk t bx.1),
    (isOpen_lt continuous_snd (c b)).mem_nhds (hk t bx.2)]
    with z h l r
  have bound : z.2 ∈ Icc (k (z.1, a)) (k (z.1, b)) :=
    ⟨le_of_lt l, le_of_lt r⟩
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (bx.1.trans bx.2).le
    (ck.comp (continuous_const.prodMk continuous_id)).continuousOn bound

  rw [← show (z.1, k (z.1, y)) = z from Prod.ext rfl e]
  exact uv (a := (z.1, y)) ⟨h, hsub hy⟩

open scoped unitInterval

theorem mono_homotopy {p : ℝ → ℝ} (cp : Continuous p) (hp : StrictMono p) :
    ∃ H : I × ℝ → ℝ, IsOpenEmbedding (fun z => (z.1, H z)) ∧
      H ∘ Prod.mk 0 = p ∧ H ∘ Prod.mk 1 = id := by
  let H (z : I × ℝ) := (1 - z.1.val)*p z.2 + z.1.val*z.2
  refine ⟨H, skew_mono (by unfold H; fun_prop) ?_, by ext; simp [H], by ext; simp [H]⟩
  intro t x y h
  change (1 - t.val)*p x + t.val*x < _
  rcases t.property.1.eq_or_lt with e|lt
  · simp [H, e.symm, hp h]
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hp h).le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left h lt)

theorem mono_push_prod {p : ℝ → ℝ} (hp : IsOpenEmbedding p) (hm : StrictMono p)
    (x : Hc (ℝ × X) n) :
    push (hp.prodMap .id) n x = x := by
  obtain ⟨H, h, e, e'⟩ := mono_homotopy hp.continuous hm
  let r := Homeomorph.prodAssoc I ℝ X
  let K (z : I × ℝ × X) := (H (z.1, z.2.1), z.2.2)
  have k : IsOpenEmbedding (fun z => (z.1, K z)) :=
    r.isOpenEmbedding.comp ((h.prodMap .id).comp r.symm.isOpenEmbedding)
  rw [push_homotopy (hq := .id) k, push_id]
  · funext z; exact Prod.ext (congrFun e z.1) rfl
  · funext z; exact Prod.ext (congrFun e' z.1) rfl

theorem anti_push_prod {p : ℝ → ℝ} (hp : IsOpenEmbedding p) (hm : StrictAnti p)
    (x : Hc (ℝ × X) n) :
    push (hp.prodMap .id) n x = -x := by
  have e := mono_push_prod ((Homeomorph.neg ℝ).isOpenEmbedding.comp hp)
    (fun _ _ h => neg_lt_neg (hm h)) x
  have k := (push_comp (hp.prodMap .id) (mirror X).isOpenEmbedding x).symm.trans e
  rw [mirror_push] at k
  exact neg_eq_iff_eq_neg.mp k

end Hc

end

end OAI.Topology.HermitianLine

/-! Adding an angular variable. Degree one winding number. -/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

open Real

/-- Coordinates on the open complement of the seam. -/
def angle (t : ℝ) := 2 * Real.arctan t

def arc (t : ℝ) := Circle.exp (angle t)

def antipode : Circle := Circle.exp π

theorem angle_mem (t) : angle t ∈ Ioo (-π) π := by
  unfold angle
  constructor <;> linarith [arctan_lt_pi_div_two t, neg_pi_div_two_lt_arctan t]

theorem angle_mono : StrictMono angle :=
  fun _ _ h => mul_lt_mul_of_pos_left (arctan_strictMono h) (by norm_num)

theorem angle_top : Tendsto angle atTop (𝓝 π) := by
  have h := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  unfold angle
  simpa [show 2 * (π/2) = π by ring] using h.const_mul 2

theorem angle_bot : Tendsto angle atBot (𝓝 (-π)) := by
  have h := tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  unfold angle
  simpa [show 2 * (π/2) = π by ring] using h.const_mul 2

theorem arc_top : Tendsto arc atTop (𝓝 antipode) :=
  Circle.exp.continuous.continuousAt.tendsto.comp angle_top

theorem arc_bot : Tendsto arc atBot (𝓝 antipode) := by
  rw [antipode, show Circle.exp π = Circle.exp (-π) by
    rw [show -π = π - 2*π by ring,Circle.exp_sub_two_pi]]
  exact Circle.exp.continuous.continuousAt.tendsto.comp angle_bot

theorem angle_continuous : Continuous angle := by unfold angle; fun_prop

theorem angle_open : IsOpenEmbedding angle :=
  let h := (Homeomorph.prodComm Unit ℝ).trans (Homeomorph.prodPUnit ℝ)
  h.isOpenEmbedding.comp
    ((skew_mono (T := Unit) (angle_continuous.comp continuous_snd)
      (fun _ => angle_mono)).comp h.symm.isOpenEmbedding)

private theorem arc_inj_aux :
    InjOn Circle.exp (Ioc (-π) π) :=
  Circle.exp_injOn_Ioc (by linarith)

theorem arc_open : IsOpenEmbedding arc :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp angle_continuous)
    (fun _ _ e => angle_mono.injective <| arc_inj_aux
      (Ioo_subset_Ioc_self (angle_mem _)) (Ioo_subset_Ioc_self (angle_mem _)) e)
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp angle_open.isOpenMap)

theorem range_arc : range arc = {antipode}ᶜ := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩ h
    exact (angle_mem t).2.ne (arc_inj_aux
      (Ioo_subset_Ioc_self (angle_mem _)) ⟨by linarith [pi_pos],le_rfl⟩ h)
  · intro h
    let a := (z : ℂ).arg
    have e := Circle.exp_arg z
    have ha : a ∈ Ioo (-π) π :=
      ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne
        (fun he => h (e.symm.trans (congrArg _ he)))⟩
    refine ⟨tan (a/2), ?_⟩
    rw [arc, angle, arctan_tan (by linarith [ha.1]) (by linarith [ha.2]),
      show 2*(a/2)=a by ring]
    exact e

theorem arc_prod_pair : OpenClosedPair (Prod.map arc id) (Prod.mk antipode : X → Circle × X) := by
  refine ⟨arc_open.prodMap .id, slice_closed _, ?_⟩
  ext ⟨z, x⟩
  constructor
  · rintro ⟨⟨t, y⟩, h⟩ ⟨w, g⟩
    exact (show arc t ∈ ({antipode}ᶜ : Set Circle) by rw [← range_arc]; exact mem_range_self _)
      (congrArg Prod.fst (h.trans g.symm))
  · intro h
    have hz : z ∈ range arc := by
      rw [range_arc]
      exact fun e => h ⟨x, Prod.ext (Eq.symm e) rfl⟩
    obtain ⟨t, rfl⟩ := hz
    exact ⟨(t, x), rfl⟩

def angular [LocallyCompactSpace X] [SecondCountableTopology X] (hn : n < 2) :
    Hc X n × Hc X (n+1) ≃+ Hc (Circle × X) (n+1) :=
  ((suspend hn).prodCongr (AddEquiv.refl _)).trans
    (arc_prod_pair.retract isProperMap_snd_of_compactSpace rfl _)

theorem angular_apply [LocallyCompactSpace X] [SecondCountableTopology X] (hn : n < 2)
    (x : Hc X n) (y : Hc X (n+1)) :
    angular hn (x, y) = push (arc_open.prodMap .id) _ (suspend hn x) +
      pull isProperMap_snd_of_compactSpace _ y := rfl

theorem arc_pair : OpenClosedPair arc (fun _ : Unit => antipode) :=
  ⟨arc_open, Function.LeftInverse.isClosedEmbedding (f := fun _ => ())
    (fun _ => rfl) continuous_const continuous_const,
    by rw [range_arc,range_const]⟩

theorem antipode_pull_surjective (n : ℕ) :
    Surjective (pull arc_pair.proper n) :=
  fun y => ⟨_, pull_left_inv arc_pair.proper
    (continuous_const (y := ())).isProperMap rfl y⟩

theorem arc_bijective (n : ℕ) : Bijective (push arc_open (n+1)) :=
  ⟨arc_pair.push_injective_all (fun m _ => antipode_pull_surjective m) _,
    arc_pair.push_surjective (discrete n)⟩

theorem line_vanish : Subsingleton (Hc ℝ 2) :=
  let e := (suspend (X := Unit) (by decide : 1 < 2)).trans
    (homeomorphEquiv (Homeomorph.prodPUnit ℝ) 2)
  ⟨fun _ _ => e.symm.injective ((discrete 0).allEq _ _)⟩

theorem circle_vanish : Subsingleton (Hc Circle 2) :=
  let e := AddEquiv.ofBijective _ (arc_bijective 1)
  ⟨fun _ _ => e.symm.injective (line_vanish.allEq _ _)⟩

def winding : Hc Circle 1 ≃+ ℤ :=
  (AddEquiv.ofBijective _ (arc_bijective 0)).symm.trans degree

theorem winding_push (x : Hc ℝ 1) : winding (push arc_open 1 x) = degree x :=
  congrArg degree ((AddEquiv.ofBijective _ (arc_bijective 0)).symm_apply_apply x)

theorem IsPhase.winding_eq {u : Circle → Circle} {x : Hc Circle 1} (h : IsPhase u x)
    {b : ℝ → ℝ} (hb : Continuous b) (he : Circle.exp ∘ b = u ∘ arc)
    {p q : ℝ} (hp : Tendsto b atBot (𝓝 p)) (hq : Tendsto b atTop (𝓝 q)) :
    tau (winding x) = q - p := by
  obtain ⟨y, rfl⟩ := (arc_bijective 0).surjective x
  obtain ⟨v, hv, t, rfl⟩ := phase_surj y
  have pv := phase_spec v hv t
  obtain ⟨l, hl, el, lo, hi⟩ := pv.degree_log
  let w := extend arc v 1
  have ew : w ∘ arc = v := funext (arc_open.injective.extend_apply _ _)
  have hw := pv.push arc_open ew (extend_apply' _ _)
  obtain ⟨a, ha, -, ea⟩ := (h.div hw).eq_zero.mp (sub_self _)
  let c := b - (a ∘ arc + l)
  have ec : Circle.exp ∘ c = 1 := by
    funext r
    change Circle.exp (b r - (a (arc r) + l r)) = 1
    rw [Circle.exp_sub, Circle.exp_add,
      show Circle.exp (b r) = u (arc r) from congrFun he _,
      show Circle.exp (a (arc r)) = u _ / w _ from congrFun ea _,
      show Circle.exp (l r) = w (arc r) from
        congrFun (el.trans ew.symm) _,
      div_mul_cancel, div_self']

  have co : c = fun _ => c 0 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq
      (hb.sub ((ha.comp arc_open.continuous).add hl))
      continuous_const
      (funext fun r => (congrFun ec r).trans (congrFun ec 0).symm) 0 rfl
  have h₀ : Tendsto c atBot (𝓝 (p - (a antipode + 0))) :=
    hp.sub ((ha.continuousAt.tendsto.comp arc_bot).add
      (tendsto_const_nhds.congr' lo.symm))
  have h₁ : Tendsto c atTop (𝓝 (q - (a antipode + tau (degree (phase v hv t))))) :=
    hq.sub ((ha.continuousAt.tendsto.comp arc_top).add
      (tendsto_const_nhds.congr' hi.symm))
  rw [co] at h₀ h₁
  rw [winding_push]
  linarith [tendsto_nhds_unique h₀ tendsto_const_nhds,
    tendsto_nhds_unique h₁ tendsto_const_nhds]

def degreeMap (u : Circle → Circle) (hu : Continuous u) :=
  winding (phase u hu eventually_cocompact)

theorem degreeMap_of_log {u : Circle → Circle} (hu : Continuous u)
    {b : ℝ → ℝ} (hb : Continuous b) (he : Circle.exp ∘ b = u ∘ Circle.exp) :
    tau (degreeMap u hu) = b π - b (-π) :=
  (phase_spec _ hu eventually_cocompact).winding_eq
    (hb.comp angle_continuous)
    (funext fun _ => congrFun he _)
    (hb.continuousAt.tendsto.comp angle_bot)
    (hb.continuousAt.tendsto.comp angle_top)

theorem degreeMap_id : degreeMap id continuous_id = 1 := by
  apply tau_injective
  rw [degreeMap_of_log continuous_id continuous_id rfl]
  change π - -π = (1 : ℤ) * (2 * π)
  push_cast; ring

theorem IsPhase.circle_id :
    IsPhase id (winding.symm 1) := by
  rw [← degreeMap_id, degreeMap, winding.symm_apply_apply]
  exact phase_spec ..

theorem IsPhase.circle (u : Circle → Circle) (hu : Continuous u) :
    IsPhase u (winding.symm (degreeMap u hu)) := by
  rw [degreeMap, winding.symm_apply_apply]
  exact phase_spec ..

theorem winding_pull_id {f : Circle → Circle} (hf : Continuous f) :
    winding (pull hf.isProperMap 1 (winding.symm 1)) = degreeMap f hf :=
  winding.eq_symm_apply.mp
    ((IsPhase.circle_id.pull hf.isProperMap).uniq (IsPhase.circle _ hf))

theorem degreeMap_mul {f g : Circle → Circle} (hf : Continuous f) (hg : Continuous g) :
    degreeMap _ (hf.mul hg) = degreeMap f hf + degreeMap g hg := by
  apply winding.symm.injective
  rw [map_add]
  exact (IsPhase.circle _ (hf.mul hg)).uniq
    ((IsPhase.circle _ hf).mul (IsPhase.circle _ hg))

theorem degreeMap_homotopy {f g : Circle → Circle} {hf : Continuous f} {hg : Continuous g}
    {H : unitInterval × Circle → Circle} (h : Continuous H)
    (e : H ∘ Prod.mk 0 = f) (k : H ∘ Prod.mk 1 = g) :
    degreeMap f hf = degreeMap g hg := by
  rw [← winding_pull_id, ← winding_pull_id,
      pull_homotopy (hq := hg.isProperMap) h.isProperMap e k]

theorem degreeMap_zero {f : Circle → Circle} (hf : Continuous f) :
    degreeMap f hf = 0 ↔ ∃ a, Continuous a ∧ Circle.exp ∘ a = f := by
  erw [degreeMap, map_eq_zero_iff winding winding.injective, phase_eq_zero]
  exact ⟨fun ⟨a, c, _, e⟩ => ⟨a, c, e⟩,
    fun ⟨a, c, e⟩ => ⟨a, c, eventually_cocompact, e⟩⟩

theorem degreeMap_const (z : Circle) :
    degreeMap (fun _ => z) continuous_const = 0 :=
  (degreeMap_zero _).mpr ⟨fun _ => (z : ℂ).arg, continuous_const, funext fun _ => Circle.exp_arg z⟩

end Hc

end

end OAI.Topology.HermitianLine

/-! Euclidean open cells and spheres. -/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

theorem vanish_homeo (e : X ≃ₜ Y)
    (h : Subsingleton (Hc Y n)) : Subsingleton (Hc X n) :=
  ⟨fun _ _ => (homeomorphEquiv e n).injective (h.allEq _ _)⟩

theorem vanish_pair {j : X → Y} {i : Z → Y}
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (P : OpenClosedPair j i)
    (h : Subsingleton (Hc X n)) (h' : Subsingleton (Hc Z n)) :
    Subsingleton (Hc Y n) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := P.push_surjective h' x
  obtain ⟨b, rfl⟩ := P.push_surjective h' y
  exact congrArg _ (h.allEq a b)

open Module

theorem vanish_fin_prod [LocallyCompactSpace X] [SecondCountableTopology X]
    {d : ℕ} (h : n < d) : Subsingleton (Hc ((Fin d → ℝ) × X) n) := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    let e : (Fin (d+1) → ℝ) ≃ₜ ℝ × (Fin d → ℝ) :=
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
        (by simp [finrank_prod, Nat.add_comm])).toHomeomorph
    apply vanish_homeo ((e.prodCongr (Homeomorph.refl X)).trans (Homeomorph.prodAssoc ..))
    cases n with
    | zero => exact real_zero
    | succ n =>
      by_cases l : n < 2
      · exact ⟨fun _ _ => (suspend l).symm.injective
          ((ih (show n < d by omega)).allEq _ _)⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
        exact vanishes_above_two

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem vanish_vector_prod [LocallyCompactSpace X] [SecondCountableTopology X]
    (h : n < finrank ℝ E) : Subsingleton (Hc (E × X) n) :=
  vanish_homeo ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).toHomeomorph.prodCongr
    (Homeomorph.refl X)) (vanish_fin_prod h)

theorem vanish_vector (h : n < finrank ℝ E) : Subsingleton (Hc E n) :=
  vanish_homeo (Homeomorph.prodPUnit E).symm (vanish_vector_prod h)

def ball (x : E) (r : ℝ) (h : 0 < r) : E ≃ₜ Metric.ball x r := by
  let g : (univ : Set E) ≃ₜ Metric.ball x r := by
    rw [← OpenPartialHomeomorph.univBall_target x h,
        ← OpenPartialHomeomorph.univBall_source x r]
    exact OpenPartialHomeomorph.toHomeomorphSourceTarget _
  exact (Homeomorph.Set.univ E).symm.trans g

end

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem vanish_sphere (h : n+2 < finrank ℝ E) :
    Subsingleton (Hc (Metric.sphere (0 : E) 1) (n+1)) := by
  cases isEmpty_or_nonempty (Metric.sphere (0 : E) 1) with
  | inl hem => exact empty _
  | inr he =>
    obtain ⟨v, hv⟩ := he.some
    have norm : ‖v‖ = 1 := by simpa using hv
    have P : OpenClosedPair (stereographic norm).symm (fun _ : Unit => ⟨v, hv⟩) :=
      ⟨isOpenEmbedding_stereographic_symm norm,
        Function.LeftInverse.isClosedEmbedding (f := fun _ => ())
          (fun _ => rfl) continuous_const continuous_const,
        by rw [range_const, range_stereographic_symm norm hv]⟩
    apply vanish_pair P _ (discrete _)
    apply vanish_vector
    let d := finrank ℝ E - 1
    have : Fact (finrank ℝ E = d + 1) := ⟨by unfold d; omega⟩
    rw [Submodule.finrank_orthogonal_span_singleton
      (n := d) (show v ≠ 0 by intro k; simp [k] at norm)]
    unfold d
    omega

end Hc

end

end OAI.Topology.HermitianLine

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

open Real

def index : Hc (ℝ × ℝ) 2 ≃+ ℤ :=
  ((suspend (by decide : 1 < 2)).symm).trans degree

def scaledCircle (R : ℝ) (z : Circle) : ℝ × ℝ := (R*(z : ℂ).re, R*(z : ℂ).im)

theorem continuous_scaledCircle : Continuous (uncurry scaledCircle) := by
  unfold uncurry scaledCircle; fun_prop

theorem scaledCircle_continuous (R) : Continuous (scaledCircle R) :=
  continuous_scaledCircle.comp (continuous_const.prodMk continuous_id)

def modulus (p : ℝ × ℝ) := ‖(⟨p.1, p.2⟩ : ℂ)‖

theorem continuous_modulus : Continuous modulus :=
  Complex.equivRealProdCLM.symm.continuous.norm

theorem modulus_scaledCircle {R : ℝ} (hR : 0 ≤ R) (z : Circle) :
    modulus (scaledCircle R z) = R := by
  unfold modulus
  rw [show (⟨(scaledCircle R z).1, (scaledCircle R z).2⟩ : ℂ) = R • (z : ℂ) by apply Complex.ext <;> simp [scaledCircle]]
  simp [abs_of_nonneg hR]

theorem eventually_scaledCircle {p : ℝ × ℝ → Prop}
    (h : ∀ᶠ x in cocompact _, p x) :
    ∀ᶠ R in atTop, ∀ z, p (scaledCircle R z) := by
  obtain ⟨k, hk, s⟩ := mem_cocompact.mp h
  obtain ⟨b, hb⟩ := (hk.image continuous_modulus).bddAbove
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop b] with R hR le z
  exact s (fun h => le.not_ge (modulus_scaledCircle hR z ▸ hb (mem_image_of_mem _ h)))

theorem scaledCircle_of {u : ℝ × ℝ → Circle} (h : (Line.of u).CompactlySupported) :
    ∀ᶠ R in atTop, Continuous (u ∘ scaledCircle R) := by
  filter_upwards [eventually_scaledCircle h] with R hR
  apply Line.has_one.mp
  intro z
  apply Line.at_one.mpr
  exact (Line.at_one.mp (hR z)).comp (scaledCircle_continuous R).continuousAt

private def clampedSin (θ : ℝ) := sin (min (π/2) (max (-(π/2)) θ))

private theorem step_clampedSin {u : ℝ → Circle} {R : ℝ} (hr : 0 < R)
    (ha : u (-R) = 1) (hb : u R = 1)
    {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    step u (scaledCircle R (Circle.exp θ)) = u (R * clampedSin θ) := by
  simp only [step, scaledCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, clampedSin]
  by_cases l : θ < -(π/2)
  · have k : cos θ < 0 := by
      rw [← cos_neg]
      exact cos_neg_of_pi_div_two_lt_of_lt (by linarith)
        (by linarith [hθ.1, pi_pos])
    rw [ite_eq_right (not_le.mpr (mul_neg_of_pos_of_neg hr k)), max_eq_left l.le,
      min_eq_right (by linarith [pi_pos]), sin_neg,sin_pi_div_two,mul_neg_one,ha]

  rw [max_eq_right (not_lt.mp l)]
  by_cases r : π/2 < θ
  · have k := cos_neg_of_pi_div_two_lt_of_lt r (by linarith [hθ.2, pi_pos])
    rw [ite_eq_right (not_le.mpr (mul_neg_of_pos_of_neg hr k)), min_eq_left r.le,
      sin_pi_div_two, mul_one, hb]
  · have k := cos_nonneg_of_mem_Icc (x := θ) ⟨not_lt.mp l, not_lt.mp r⟩
    rw [ite_eq_left (mul_nonneg hr.le k), min_eq_right (not_lt.mp r)]

theorem IsPhase.scaledCircle_step {u : ℝ → Circle} {x : Hc ℝ 1} (h : IsPhase u x) :
    ∀ᶠ R in atTop, IsPhase (step u ∘ scaledCircle R) (winding.symm (degree x)) := by
  obtain ⟨a, ca, e, hlo, hhi⟩ := h.degree_log
  filter_upwards [scaledCircle_of h.step_lineClass.tail, eventually_gt_atTop (0 : ℝ),
    tendsto_neg_atTop_atBot.eventually hlo, hhi] with R c hr lo hi
  have lo' : u (-R) = 1 := by
    rw [← e, comp_apply, lo];exact Circle.exp_zero
  have hi' : u R = 1 := by
    rw [← e, comp_apply, hi];exact exp_tau _
  let b θ := a (R * clampedSin θ)
  have cb : Continuous b := by unfold b clampedSin; fun_prop

  have g : degreeMap _ c = degree x := by
    apply tau_injective
    rw [degreeMap, (phase_spec _ c eventually_cocompact).winding_eq
        (cb.comp angle_continuous) _
        (cb.continuousAt.tendsto.comp angle_bot)
        (cb.continuousAt.tendsto.comp angle_top)]
    · have z₀ : clampedSin (-π) = -1 := by
        rw [clampedSin, max_eq_left (by linarith [pi_pos]), min_eq_right (by linarith [pi_pos]),
          sin_neg, sin_pi_div_two]
      have z₁ : clampedSin π = 1 := by
        rw [clampedSin, max_eq_right (by linarith [pi_pos]), min_eq_left (by linarith [pi_pos]),
          sin_pi_div_two]
      simp [b, z₀, z₁, hi, lo]
    · exact funext fun t => (congrFun e _).trans
        (step_clampedSin hr lo' hi' (angle_mem t)).symm
  rw [← g]
  exact IsPhase.circle _ _

theorem scaledCircle_regular {u : ℝ × ℝ → Circle} (cu : Continuous u) (R : ℝ) :
    IsPhase (u ∘ scaledCircle R) 0 := by
  have h := IsPhase.circle _ (cu.comp (scaledCircle_continuous R))
  have e : degreeMap _ (cu.comp (scaledCircle_continuous R)) = 0 := by
    symm
    rw [← degreeMap_const (u (0, 0))]
    exact degreeMap_homotopy
      (cu.comp (continuous_scaledCircle.comp
        (show Continuous (fun z : unitInterval × Circle => (z.1.val * R,z.2)) by fun_prop)))
      (by funext; simp [scaledCircle])
      (by funext; simp [scaledCircle])
  rwa [e, map_zero] at h

theorem scaledCircle_null {u : ℝ × ℝ → Circle} (h : IsLineClass (Line.of u) 0) :
    ∀ᶠ R in atTop, IsPhase (u ∘ scaledCircle R) 0 := by
  obtain ⟨v, hv, s⟩ := h.eq_zero.mp rfl
  filter_upwards [eventually_scaledCircle s] with R e
  have cu := (Line.has_of u).continuous hv
  have g : (u/v) ∘ scaledCircle R = u ∘ scaledCircle R := by
    funext z; rw [comp_apply, Pi.div_apply, e z, Pi.one_apply, div_one]
    rfl
  rw [← g]
  exact scaledCircle_regular cu R

theorem IsLineClass.scaledCircle_eventually {u : ℝ × ℝ → Circle} {x : Hc (ℝ × ℝ) 2}
    (h : IsLineClass (Line.of u) x) :
    ∀ᶠ R in atTop, IsPhase (u ∘ scaledCircle R) (winding.symm (index x)) := by
  obtain ⟨y, rfl⟩ := (suspend (by decide : 1 < 2)).surjective x
  rw [index, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  obtain ⟨v, c, s, rfl⟩ := phase_surj y
  have hv := phase_spec v c s
  have hd := h.div hv.step_lineClass
  rw [← map_div, sub_self] at hd
  filter_upwards [scaledCircle_null hd, hv.scaledCircle_step] with R a b
  simpa only [div_mul_cancel, zero_add,
      show (u / step v) ∘ scaledCircle R = (u ∘ scaledCircle R) / (step v ∘ scaledCircle R) from rfl]
    using a.mul b

end Hc

end

end OAI.Topology.HermitianLine
