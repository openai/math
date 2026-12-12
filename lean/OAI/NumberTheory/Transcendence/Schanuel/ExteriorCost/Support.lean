module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Logistic
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Sphere

/-!
# Uniqueness of configuration prices

For a nonempty finite configuration, `Config.Price.eq_cost` identifies its price with the
logistic integral of its support function. The shear inequality gives additivity under
Minkowski addition of a segment. Density on the unit sphere extends the formula to general
support functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

namespace Config

open Logistic

def shift (P : Finset Pos) (v : Pos) := P.image (· + v)

/-- Configuration axioms. No value on the empty set needed. -/
structure Price (ν : Finset Pos → ℝ) : Prop where
  mono {P Q} : P.Nonempty → P ⊆ Q → ν P ≤ ν Q
  shift_eq {P} (v) : P.Nonempty → ν (shift P v) = ν P + v.2
  pair (v) : ν {0,v} = duo v
  sublinear {P Q} : P.Nonempty → Q.Nonempty →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ν (Finset.image₂ (fun x y => a • x + b • y) P Q) ≤ a * ν P + b * ν Q
  shear {P V Q} : P.Nonempty → V.Nonempty → Q.Nonempty →
    ν (P ∪ Q) + ν V ≤ ν (P ∪ V) + ν (V ∪ Q)

@[simp] lemma mem_shift {P v x} :
    x ∈ shift P v ↔ ∃ p ∈ P, p+v=x := Finset.mem_image

lemma upper {ν} (h : Price ν) {P} (hP : P.Nonempty) (v) :
    ν (P ∪ shift P v) ≤ ν P + duo v := by
  have e : Finset.image₂ (fun x y => (1:ℝ) • x + (1:ℝ) • y) P ({0,v} : Finset Pos)
      = P ∪ shift P v := by
    ext x
    simp only [Finset.mem_image₂, one_smul, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, mem_shift]
    constructor
    · rintro ⟨p,hp,y,rfl|rfl,rfl⟩
      · exact Or.inl (by simpa)
      · exact Or.inr ⟨p,hp,rfl⟩
    · rintro (hx|⟨p,hp,rfl⟩)
      · exact ⟨x,hx,0,.inl rfl,add_zero _⟩
      · exact ⟨p,hp,v,.inr rfl,rfl⟩
  simpa only [e, h.pair, one_mul] using
    h.sublinear hP (Finset.insert_nonempty 0 {v}) zero_le_one zero_le_one

lemma duo_double (v) : duo (v+v) = duo v + duo v := by
  have hi : Integrable (fun w => max 0 (pay v w)) law :=
    (integrable_const _).sup (intPay v)
  rw [duo, duo, ← integral_add hi hi]
  congr 1; ext w
  simp [pay, inner_add_right]
  grind

variable {ν : Finset Pos → ℝ}

lemma Price.segment (h : Price ν) {P} (hP : P.Nonempty) (v) :
    ν (P ∪ shift P v) = ν P + duo v := by
  refine le_antisymm (upper h hP v) ?_
  let f (z) := ν P + duo z - ν (P ∪ shift P z)
  have hb : BddAbove (range f) := by
    obtain ⟨p,hp⟩ := hP
    refine ⟨ν P - p.2, ?_⟩
    rintro _ ⟨z,rfl⟩
    have hn := Finset.insert_nonempty 0 ({z} : Finset Pos)
    have hm : ν (shift {0,z} p) ≤ ν (P ∪ shift P z) := by
      apply h.mono (P := shift {0,z} p) (hn.image _)
      intro x hx
      simp only [mem_shift, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_union]
      rcases hx with ⟨y,rfl|rfl,rfl⟩
      · exact Or.inl (by simpa)
      · exact Or.inr (mem_shift.mpr ⟨p,hp,add_comm ..⟩)
    rw [h.shift_eq _ hn, h.pair] at hm
    unfold f
    linarith
  have hl : (⨆ z, f z) ≤ (⨆ z, f z)/2 := by
    refine ciSup_le (fun z => ?_)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_ciSup hb (z+z)) (by norm_num))
    have hs := h.shear (V := shift P z) (Q := shift P (z+z)) hP (hP.image _) (hP.image _)
    have e : shift P z ∪ shift P (z+z) = shift (P ∪ shift P z) z := by
      simp only [shift, Finset.image_union, Finset.image_image, Function.comp_def, add_assoc]
    rw [e, h.shift_eq z hP, h.shift_eq z (hP.mono Finset.subset_union_left)] at hs
    dsimp only [f]
    rw [duo_double]
    linarith
  have hn : f v ≤ 0 := by linarith [le_ciSup hb v]
  exact sub_nonpos.mp hn

lemma Price.insert_le (h : Price ν) {Q : Finset Pos}
    {p} (hp : p ∈ convexHull ℝ (Q : Set Pos)) :
    ν (insert p Q) ≤ ν Q := by
  suffices convexHull ℝ (Q : Set Pos) ⊆ {p | ν (insert p Q) ≤ ν Q} from this hp
  apply convexHull_min
  · intro p hp
    simp [Finset.insert_eq_of_mem (show p ∈ Q from hp)]
  · rintro x (hx : ν (insert x Q) ≤ ν Q) y (hy : ν (insert y Q) ≤ ν Q) a b ha hb e
    apply le_trans _ (le_trans (h.sublinear (Finset.insert_nonempty x Q)
      (Finset.insert_nonempty y Q) ha hb) ?_)
    · apply h.mono (Finset.insert_nonempty ..)
      intro z hz
      rw [Finset.mem_image₂]
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · exact ⟨z, by simp [hz], z, by simp [hz], by rw [← add_smul, e, one_smul]⟩
    · calc
        _ ≤ a * ν Q + b * ν Q := by gcongr
        _ = _ := by rw [← add_mul,e,one_mul]

lemma Price.hull_le (h : Price ν) {P Q : Finset Pos} (hP : P.Nonempty)
    (hPQ : ∀ p ∈ P, p ∈ convexHull ℝ (Q : Set Pos)) : ν P ≤ ν Q := by
  apply le_trans (h.mono hP (Finset.subset_union_left (s₂ := Q)))
  clear hP
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P _ ih =>
    rw [Finset.insert_union]
    refine (h.insert_le ?_).trans (ih (fun _ hx => hPQ _ (Finset.mem_insert_of_mem hx)))
    exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hPQ p (by simp))

abbrev E := WithLp 2 Pos
abbrev Sphere := Metric.sphere (0:E) 1
abbrev Func := C(Sphere, ℝ)

def lin (p : Pos) : Func := ⟨fun x => ⟪(x:E), WithLp.toLp 2 p⟫, by fun_prop⟩

def hinge (p : Pos) : Func := ⟨fun x => max 0 (lin p x), by fun_prop⟩

@[simp] lemma lin_add (p q : Pos) (x) :
    lin (p+q) x = lin p x + lin q x := by simp [lin,inner_add_right]

@[simp] lemma lin_smul (a : ℝ) (p : Pos) (x) :
    lin (a • p) x = a * lin p x := by simp [lin,inner_smul_right]

lemma hinge_pos_smul {a : ℝ} (ha : 0 ≤ a) (p : Pos) :
    hinge (a • p) = a • hinge p := by
  ext x
  simp [hinge, mul_max_of_nonneg _ _ ha]

def supp {P : Finset Pos} (hP : P.Nonempty) : Func :=
  ⟨fun x => P.sup' hP (fun p => lin p x), by fun_prop⟩

lemma lin_le {P : Finset Pos} (hP : P.Nonempty) {p} (hp : p ∈ P) (x) :
    lin p x ≤ supp hP x := Finset.le_sup' (fun p => lin p x) hp

lemma reach {P : Finset Pos} (hP : P.Nonempty) (x) :
    ∃ p ∈ P, supp hP x = lin p x := Finset.exists_mem_eq_sup' hP _

def unit (v : E) (h : v ≠ 0) : Sphere :=
  ⟨‖v‖⁻¹ • v, by simp [norm_smul,h]⟩

lemma lin_unit (v : E) (h : v ≠ 0) (p : Pos) :
    ‖v‖ * lin p (unit v h) = ⟪v,WithLp.toLp 2 p⟫ := by
  change ‖v‖ * ⟪‖v‖⁻¹ • v,WithLp.toLp 2 p⟫ = _
  rw [real_inner_smul_left, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h)]

lemma Price.le_of_supp (h : Price ν) {P Q : Finset Pos} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hs : ∀ x, supp hP x ≤ supp hQ x) : ν P ≤ ν Q := by
  apply h.hull_le hP
  intro p hp
  by_contra he
  obtain ⟨f,r,lo,hi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Q.finite_toSet.isCompact_convexHull ℝ).isClosed he
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective
    (f.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Plane ℝ).toContinuousLinearMap)
  have e (z : Pos) : ⟪v,WithLp.toLp 2 z⟫ = f z :=
    congrArg (fun g : E →L[ℝ] ℝ => g (WithLp.toLp 2 z)) hv
  have l (q) (hq : q ∈ Q) : ⟪v,WithLp.toLp 2 q⟫ < ⟪v,WithLp.toLp 2 p⟫ := by
    rw [e,e]
    exact lt_trans (lo _ (subset_convexHull ℝ _ hq)) hi
  have hn : v ≠ 0 := by
    obtain ⟨q,hq⟩ := hQ
    intro he
    simpa [he] using l q hq
  obtain ⟨q,hq,eq⟩ := reach hQ (unit v hn)
  apply (l q hq).not_ge
  rw [← lin_unit v hn, ← lin_unit v hn, ← eq]
  exact mul_le_mul_of_nonneg_left ((lin_le hP hp _).trans (hs _)) (norm_nonneg _)

lemma segment_ne {P : Finset Pos} (hP : P.Nonempty) (v) : (P ∪ shift P v).Nonempty :=
  hP.mono Finset.subset_union_left

lemma supp_segment {P : Finset Pos} (hP : P.Nonempty) (v) (x) :
    supp (segment_ne hP v) x = supp hP x + hinge v x := by
  change _ = supp hP x + max 0 (lin v x)
  rw [add_max, add_zero]
  apply le_antisymm
  · obtain ⟨p,hp,e⟩ := reach (segment_ne hP v) x
    rw [e]
    rcases Finset.mem_union.mp hp with h|h
    · exact le_max_of_le_left (lin_le hP h x)
    · obtain ⟨p,hp',rfl⟩ := mem_shift.mp h
      rw [lin_add]
      exact le_max_of_le_right (by gcongr; exact lin_le hP hp' x)
  · obtain ⟨p,hp,e⟩ := reach hP x
    rw [e, ← lin_add]
    exact max_le (lin_le _ (Finset.mem_union_left _ hp) _)
      (lin_le _ (Finset.mem_union_right _ (mem_shift.mpr ⟨p,hp,rfl⟩)) _)

/-! ### Integration on the open upper hemisphere -/

def point (w : Space) : E := WithLp.toLp 2 (plane w,1)

lemma point_ne (w : Space) : point w ≠ 0 := by
  intro h
  simpa [point] using congrArg WithLp.snd h

def direction (w : Space) : Sphere := unit (point w) (point_ne _)

lemma direction_pay (p : Pos) (w) :
    ‖point w‖ * lin p (direction w) = pay p w := by
  rw [direction, lin_unit]
  simp [point,pay]

lemma direction_pos (w) : 0 < lin (0,1) (direction w) := by
  rw [← mul_pos_iff_of_pos_left (norm_pos_iff.mpr (point_ne w)), direction_pay]
  simp [pay]

lemma point_fun :
    point = fun w => X w • (WithLp.toLp 2 (loc 1 0,0) : E) +
      Y w • WithLp.toLp 2 (loc 0 1,0) + WithLp.toLp 2 (0,1) := by
  ext w
  apply WithLp.ofLp_injective

  apply Prod.ext
  · ext i; fin_cases i <;> simp [point,plane]
  all_goals simp [point,plane]

@[fun_prop] lemma point_cont : Continuous point := by rw [point_fun]; fun_prop

lemma int_point : Integrable point law := by
  rw [point_fun]
  exact ((intX.smul_const _).add (intY.smul_const _)).add (integrable_const _)

@[fun_prop] lemma direction_cont : Continuous direction := by
  unfold direction unit
  exact ((point_cont.norm.inv₀ (fun _ => norm_ne_zero_iff.mpr (point_ne _))).smul point_cont).subtype_mk _

lemma int_f (f : Func) : Integrable (fun w => ‖point w‖ * f (direction w)) law := by
  refine (int_point.norm.mul_const ‖f‖).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
  rw [norm_mul, norm_norm]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

def cost : Func →ₗ[ℝ] ℝ where
  toFun f := ∫ w, ‖point w‖ * f (direction w) ∂law
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add, integral_add (int_f _) (int_f _)]
  map_smul' t f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul,
      RingHom.id_apply]

lemma cost_hinge (v) : cost (hinge v) = duo v := by
  change (∫ w, ‖point w‖ * max 0 (lin v (direction w)) ∂law) = _
  simp_rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero, direction_pay]
  rfl

lemma cost_mono {f g : Func} (h : ∀ x, f x ≤ g x) : cost f ≤ cost g :=
  integral_mono (int_f f) (int_f g) (fun _ => mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

/-! ### Majorization -/

def Valid (ν : Finset Pos → ℝ) (g : Func) : Prop :=
  ∀ {P Q : Finset Pos} (hP : P.Nonempty) (hQ : Q.Nonempty),
    (∀ x, supp hP x ≤ supp hQ x + g x) → ν P ≤ ν Q + cost g

def moves (ν : Finset Pos → ℝ) : Submodule ℝ Func where
  carrier := {f | ∀ (a : ℝ) (g), Valid ν g → Valid ν (g + a • f)}
  zero_mem' := fun a g hg => by simpa
  add_mem' := fun hf₁ hf₂ a g hg => by
    rw [smul_add, ← add_assoc]
    exact hf₂ _ _ (hf₁ _ _ hg)
  smul_mem' := fun c _ hf a g hg => by
    rw [smul_smul]
    exact hf _ _ hg

lemma Price.valid_zero (h : Price ν) : Valid ν 0 := by
  intro P Q hP hQ hle
  rw [map_zero, add_zero]
  exact h.le_of_supp hP hQ fun x => by simpa using hle x

lemma Price.hinge_move (h : Price ν) (v) : hinge v ∈ moves ν := by
  intro a g hg P Q hP hQ hm
  rcases le_total 0 a with ha|ha
  · rw [← hinge_pos_smul ha] at hm ⊢
    have hs := hg hP (segment_ne hQ (a • v)) fun x => by
      rw [supp_segment hQ, add_assoc, add_comm _ (g x)]
      exact hm x
    rw [h.segment hQ] at hs
    rw [map_add, cost_hinge]
    linarith
  · have e : a • hinge v = -hinge ((-a) • v) := by
      rw [hinge_pos_smul (neg_nonneg.mpr ha), neg_smul, neg_neg]
    rw [e] at hm ⊢
    have hs := hg (segment_ne hP ((-a) • v)) hQ fun x => by
      specialize hm x
      simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply] at hm
      rw [supp_segment hP]
      linarith
    rw [h.segment hP] at hs
    rw [map_add, map_neg, cost_hinge]
    linarith

lemma Price.lin_move (h : Price ν) (v) : lin v ∈ moves ν := by
  have e : lin v = hinge v - hinge (-v) := by
    ext x
    have hm := lin_smul (-1) v x
    rw [neg_one_smul, neg_one_mul] at hm
    change _ = max 0 (lin v x) - max 0 (lin (-v) x)
    rw [hm]
    grind
  rw [e]
  exact (moves ν).sub_mem (h.hinge_move _) (h.hinge_move _)

@[simp] lemma lin_antipode (v) (x) : lin v (-x) = -lin v x := by
  change ⟪-(x:E),WithLp.toLp 2 v⟫ = -⟪(x:E),WithLp.toLp 2 v⟫
  rw [inner_neg_left]

def sym : Func →ₗ[ℝ] Func where
  toFun f := ⟨fun x => f x + f (-x), by fun_prop⟩
  map_add' f g := by ext; simp; ring
  map_smul' a f := by ext; simp; ring

def triangles : Set Func :=
  {f | ∃ v w : E, ∀ x : Sphere, f x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}

lemma Price.sym_move (h : Price ν) :
    Submodule.span ℝ triangles ≤ Submodule.comap sym (moves ν) := by
  rw [Submodule.span_le]
  rintro f ⟨v,w,e⟩
  let a := v.ofLp
  let b := w.ofLp
  change ∀ x, f x = max (max 0 (lin a x)) (lin b x) at e
  change sym f ∈ moves ν
  have ef : sym f = hinge a + hinge ((-1:ℝ) • b) + hinge (b+(-1:ℝ) • a) := by
    ext x
    change f x + f (-x) =
      max 0 (lin a x) + max 0 (lin _ x) + max 0 (lin _ x)
    simp only [e, lin_antipode, lin_add, lin_smul, neg_one_mul]
    clear e; generalize lin a x = A; generalize lin b x = B
    grind
  rw [ef]
  exact (moves ν).add_mem ((moves ν).add_mem (h.hinge_move _) (h.hinge_move _)) (h.hinge_move _)

lemma Price.even_approx (h : Price ν) (f : Func) (hf : ∀ x, f (-x) = f x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ moves ν, (∀ x, f x ≤ g x) ∧ (∀ x, g x ≤ f x + ε) := by
  let f' : Func := ⟨fun x => (f x + ε/2)/2, by fun_prop⟩
  have hd : Dense (Submodule.span ℝ triangles : Set Func) := SphereMoments.dense_triangles E
  obtain ⟨g,hg,d⟩ := hd.exists_dist_lt f' (by positivity : 0 < ε/4)
  have i (x) : |(f x + ε/2)/2 - g x| < ε/4 := lt_of_le_of_lt
    ((f'-g).norm_coe_le_norm x) (by rwa [← dist_eq_norm_sub])
  refine ⟨sym g, h.sym_move hg, fun x => ?_, fun x => ?_⟩
  · change _ ≤ g x + g (-x)
    linarith [(abs_lt.mp (i x)).2, (abs_lt.mp (i (-x))).2, hf x]
  · change g x + g (-x) ≤ _
    linarith [(abs_lt.mp (i x)).1, (abs_lt.mp (i (-x))).1, hf x]

lemma Price.valid_even (h : Price ν) (f : Func) (hf : ∀ x, f (-x) = f x) :
    Valid ν f := by
  intro P Q hP hQ hle
  have hl : Tendsto (fun ε => ν Q + (cost f + ε * cost 1)) (𝓝[>] 0) (𝓝 (ν Q + cost f)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    convert! (show Continuous (fun ε => ν Q + (cost f + ε * cost 1)) by fun_prop).tendsto 0 using 2
    simp
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg,h₁,h₂⟩ := h.even_approx f hf ε hε
  have v : Valid ν (0 + (1:ℝ) • g) := hg 1 0 h.valid_zero
  rw [one_smul, zero_add] at v
  refine (v hP hQ (fun x => (hle x).trans (by gcongr; exact h₁ x))).trans ?_
  have c : cost g ≤ cost (f+ε • (1 : Func)) := cost_mono (fun x => by simpa using h₂ x)
  rw [map_add, map_smul, smul_eq_mul] at c
  gcongr

def major (f : Func) (n : ℝ) : Func :=
  ⟨fun x => max (f x) (f (-x) - 2*n*lin (0,1) x), by fun_prop⟩

lemma Price.valid_major (h : Price ν) (f : Func) (n : ℝ) : Valid ν (major f n) := by
  rw [← add_neg_cancel_right (major f n) (n • lin (0,1)), ← neg_smul]
  apply h.lin_move
  apply h.valid_even
  intro x
  simp [major, ← max_add_add_right]
  rw [max_comm]
  ring_nf

lemma major_limit (f : Func) :
    Tendsto (fun n => cost (major f n)) atTop (𝓝 (cost f)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖point w‖ * ‖f‖)
    (Eventually.of_forall fun n => (int_f (major f n)).aestronglyMeasurable)
    ?_ (int_point.norm.mul_const _) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
    refine ae_of_all _ fun w => ?_
    rw [norm_mul, norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_trans ?_ (le_max_left (f (direction w)) _), max_le ?_ ?_⟩
    · exact (abs_le.mp (f.norm_coe_le_norm _)).1
    · exact (abs_le.mp (f.norm_coe_le_norm _)).2
    · exact le_trans (sub_le_self _ (mul_nonneg (by positivity) (direction_pos w).le))
        (abs_le.mp (f.norm_coe_le_norm _)).2
  · refine ae_of_all _ fun w => tendsto_nhds_of_eventually_eq ?_
    have ht : Tendsto (fun n => 2*n*lin (0,1) (direction w)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num)).atTop_mul_const (direction_pos w)
    filter_upwards [ht.eventually
      (eventually_ge_atTop (f (-direction w) - f (direction w)))] with n hn
    congr 1
    exact max_eq_left (by linarith)

lemma Price.valid (h : Price ν) (f : Func) : Valid ν f := by
  intro P Q hP hQ he
  refine ge_of_tendsto ((major_limit f).const_add _) (Eventually.of_forall fun n => ?_)
  apply h.valid_major f n hP hQ
  intro x
  apply (he x).trans
  gcongr
  exact le_max_left ..

lemma supp_zero (h : ({0} : Finset Pos).Nonempty) : supp h = 0 := by
  ext; simp [supp, lin]

/-- Uniqueness: every configuration price integrates its support. -/
theorem Price.eq_cost (h : Price ν) {P} (hP : P.Nonempty) : ν P = cost (supp hP) := by
  have hz : ν {0} = 0 := by simpa [duo,pay] using h.pair 0
  apply le_antisymm
  · simpa only [hz,zero_add] using h.valid (supp hP) hP (Finset.singleton_nonempty 0)
      (fun x => by rw [supp_zero, ContinuousMap.zero_apply, zero_add])
  · have he := h.valid (-(supp hP)) (Finset.singleton_nonempty 0) hP (fun x => by
      rw [supp_zero, ContinuousMap.zero_apply, ContinuousMap.neg_apply, add_neg_cancel])
    rw [map_neg, hz] at he
    linarith

lemma Price.trio_eq (h : Price ν) (p q r : Pos) : ν {p,q,r} = trio p q r := by
  rw [h.eq_cost (Finset.insert_nonempty ..)]
  change (∫ w, _ ∂law) = _
  unfold trio
  congr 1; ext w
  simp [supp,mul_max_of_nonneg _ _ (norm_nonneg _), direction_pay]
  rw [← max_assoc, max_comm]

end Config

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
