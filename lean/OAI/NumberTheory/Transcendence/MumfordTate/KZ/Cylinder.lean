module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cuts
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Toric
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Cylindrical step for polynomial preparation

Fiber the working cube by intervals; subdivide each interval at polynomial
roots and critical points. After preparing endpoint and Taylor data in the
base, use one chart based at each end of each subinterval, with fiber
coordinate parameterizing half of that subinterval.

It remains to perform a toric subdivision on such a chart to make the
terms of each Taylor expansion comparable to one another. Here we get
the benefit of the extra points marked: the value of the polynomial is
prepared, by the firm evaluation lemma.

This gives the full induction for rectilinearizing semialgebraic functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo Polynomial
open scoped ContDiff

variable {n : ℕ}

abbrev tl (x : BoxSpace (n+1)) : BoxSpace n := Fin.tail x

abbrev join (z : ℝ) (x : BoxSpace n) : BoxSpace (n+1) := Fin.cons z x

lemma tl_maps : MapsTo tl box (@box n) :=
  fun _ hx => mem_box.mpr fun i => mem_box.mp hx i.succ

lemma join_box {z} {x : BoxSpace n} (hz : z ∈ Ioo 0 1) (hx : x ∈ box) :
    join z x ∈ box := by
  refine mem_box.mpr (fun i => ?_)
  cases i using Fin.cases
  · simpa [join] using hz
  · simpa [join] using mem_box.mp hx _

@[simp] lemma tl_join (z) (x : BoxSpace n) : tl (join z x) = x := Fin.tail_cons ..

@[simp] lemma head_join (z) (x : BoxSpace n) : join z x 0 = z := Fin.cons_zero ..

@[simp] lemma join_tl (x : BoxSpace (n+1)) : join (x 0) (tl x) = x := Fin.cons_self_tail _

lemma Ready.tail {f : BoxSpace n → ℝ} (hf : Ready f) : Ready (fun x => f (tl x)) :=
  hf.comp (fun i => Ready.coord i.succ) tl_maps

variable {ι : Type} {s : BoxSpace n → Set ℝ}

namespace Fan

variable (F : Fan ι s)

/-- Cylindrical chart over base chart τ. -/
def cyl (τ : MapBox n) (i : ι) : MapBox (n+1) := fun x =>
  let y := τ (tl x)
  join (F.a i y + F.b i y * x 0) y

structure Base (τ : MapBox n) : Prop where
  chart : Chart τ
  maps : MapsTo τ box box
  jacobian : Ready (jac τ)
  ra (i) : Ready (F.a i ∘ τ)
  rb (i) : Ready (F.b i ∘ τ)

def Live (τ : MapBox n) (i : ι) : Prop := ∀ x ∈ box, F.b i (τ x) ≠ 0

variable {F} {τ : MapBox n} {i : ι}

lemma Base.live (h : F.Base τ) {x} (hx : x ∈ box) (hxi : F.b i (τ x) ≠ 0) : F.Live τ i :=
  (h.rb i).ne_or_zero.resolve_right (fun hz => hxi (hz x hx))

lemma Base.smooth (h : F.Base τ) (i) : ContDiffOn ℝ ω (F.cyl τ i) box := by
  refine contDiffOn_pi.mpr fun k => ?_
  cases k using Fin.cases with
  | zero =>
    simp only [cyl, head_join]
    exact (h.ra i).tail.smooth.add
      ((h.rb i).tail.smooth.mul (Ready.coord _).smooth)
  | succ k =>
    simp only [cyl, join, Fin.cons_succ]
    have ht : ContDiffOn ℝ ω tl (@box (n+1)) :=
      contDiffOn_pi.mpr fun i => (Ready.coord i.succ).smooth
    exact contDiffOn_pi.mp (h.chart.smooth.comp ht tl_maps) k

lemma Base.jac_cyl (h : F.Base τ) (i) {x} (hx : x ∈ box) :
    jac (F.cyl τ i) x = F.b i (τ (tl x)) * jac τ (tl x) := by
  have hd := ((h.smooth i).contDiffAt (open_box.mem_nhds hx)).differentiableAt (by simp)
  have hm : (jm (F.cyl τ i) x).submatrix Fin.succ Fin.succ = jm τ (tl x) := by
    ext j k
    rw [Matrix.submatrix_apply, jm_apply hd, jm_apply (h.chart.deriv (tl_maps hx))]
    simp only [cyl, join, Fin.cons_succ, tl, Fin.tail_update_succ]
    rfl
  rw [← jm_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h₀ : jm (F.cyl τ i) x 0 0 = F.b i (τ (tl x)) := by
    rw [jm_apply hd]
    simp [cyl]
  have hz (j : Fin n) : jm (F.cyl τ i) x j.succ 0 = 0 := by
    rw [jm_apply hd]
    simp [cyl, join]
  simp [h₀, hz, hm, jm_det]

lemma Base.ready_jac (h : F.Base τ) (i) : Ready (jac (F.cyl τ i)) :=
  ((h.rb i).tail.mul h.jacobian.tail).congr fun _ hx => (h.jac_cyl i hx).symm

lemma Base.maps_cyl (h : F.Base τ) (hi : F.Live τ i) : MapsTo (F.cyl τ i) box box := by
  intro x hx
  have hx0 := mem_box.mp hx 0
  exact join_box (F.good _ _ (hi _ (tl_maps hx)) _ ⟨hx0.1, hx0.2.trans one_lt_two⟩).1
    (h.maps (tl_maps hx))

lemma eqtl {σ : MapBox n} {j x y} (e : F.cyl τ i x = F.cyl σ j y) :
    τ (tl x) = σ (tl y) := by simpa [cyl] using congrArg tl e

lemma eqline {σ : MapBox n} {j x y} (e : F.cyl τ i x = F.cyl σ j y) :
    F.a i (τ (tl x)) + F.b i (τ (tl x)) * x 0 =
      F.a j (τ (tl x)) + F.b j (τ (tl x)) * y 0 := by
  simpa [cyl, ← eqtl e] using congrFun e 0

lemma Base.chart_cyl (h : F.Base τ) (hi : F.Live τ i)
    (ha : SA ∅ (F.a i)) (hb : SA ∅ (F.b i)) : Chart (F.cyl τ i) where
  sa := by
    have ht := h.chart.sa
    apply SA.pi
    intro k
    cases k using Fin.cases <;> simp [cyl, join] <;> sadef
  smooth := h.smooth i
  ne x hx := by
    rw [h.jac_cyl i hx]
    exact mul_ne_zero (hi _ (tl_maps hx)) (h.chart.ne _ (tl_maps hx))
  inj := by
    intro x hx y hy e
    have ht := h.chart.inj (tl_maps hx) (tl_maps hy) (eqtl e)
    have h₀ := mul_left_cancel₀ (hi _ (tl_maps hx)) (add_left_cancel (eqline e))
    rw [← join_tl x, ← join_tl y, ht, h₀]

lemma fiber_closure (F : Fan ι s) (τ : MapBox n) (i) {x} (hx : x ∈ box)
    {t} (ht : t ∈ Icc (0:ℝ) 1) :
    join (F.a i (τ x) + F.b i (τ x) * t) (τ x) ∈ closure (F.cyl τ i '' box) := by
  let f (t : ℝ) := join (F.a i (τ x) + F.b i (τ x) * t) (τ x)
  have hc : Continuous f := by unfold f join; fun_prop
  rw [← closure_Ioo zero_ne_one] at ht
  refine closure_mono ?_ (mem_closure_image (f := f) hc.continuousAt ht)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨join u x, join_box hu hx, by simp [cyl, f]⟩

lemma cyl_cover (F : Fan ι s) (ha : ∀ i, SA ∅ (F.a i)) (hb : ∀ i, SA ∅ (F.b i))
    {κ : Type} {t : κ → MapBox n} (ht : Cover box t) (h : ∀ k, F.Base (t k)) :
    Cover box (fun p : {p : κ × ι // F.Live (t p.1) p.2} =>
      F.cyl (t p.val.1) p.val.2) where
  chart p := (h _).chart_cyl p.property (ha _) (hb _)
  maps p := (h _).maps_cyl p.property
  sep := by
    rintro ⟨⟨k, i⟩, hi⟩ ⟨⟨l, j⟩, hj⟩ x y hx hy e
    obtain rfl := ht.sep k l (tl_maps hx) (tl_maps hy) (eqtl e)
    obtain rfl := F.sep _ i j (hi _ (tl_maps hx)) (hj _ (tl_maps hx)) _
      (mem_box.mp hx 0) _ (mem_box.mp hy 0) (eqline e)
    rfl
  dense := by
    intro x hx
    rw [← join_tl x]
    have hc : Continuous (join (x 0) : BoxSpace n → BoxSpace (n+1)) := by unfold join; fun_prop
    refine closure_minimal ?_ isClosed_closure
      (mem_closure_image hc.continuousAt (ht.dense (tl_maps hx)))
    rw [image_iUnion]
    refine iUnion_subset fun k => ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨i, hi, z, hz, e⟩ := F.cover (t k y) _ (mem_box.mp hx 0)
    rw [← e]
    refine closure_mono ?_ (F.fiber_closure (t k) i hy hz)
    exact fun _ h' => mem_iUnion.mpr ⟨⟨(k, i), (h k).live hy hi⟩, h'⟩

end Fan

variable {κ : Type}

def cuts (p : κ → Polynomial (Poly n)) (x : BoxSpace n) : Set ℝ :=
  {y | ∃ j, Mark (sp (p j) x) y ∨ Mark (sp (derivative (p j)) x) y}

lemma fan_cuts [Finite κ] (p : κ → Polynomial (Poly n)) :
    ∃ (ι : Type) (_ : Finite ι) (F : Fan ι (cuts p)),
      (∀ i, SA ∅ (F.a i)) ∧ ∀ i, SA ∅ (F.b i) := by
  let := Fintype.ofFinite κ
  have hf : ∀ x, (cuts p x).Finite := by
    intro x
    simp only [cuts, ofPred_exists, ofPred_or]
    exact finite_iUnion fun j => (finite_mark _).union (finite_mark _)
  let d := ∑ j, ((p j).natDegree + (derivative (p j)).natDegree)
  have hd : ∀ x, (cuts p x).ncard < d+1 := by
    intro x
    simp only [cuts, ofPred_exists, ofPred_or]
    refine Nat.lt_succ_of_le ((ncard_iUnion_le_of_fintype _).trans ?_)
    exact Finset.sum_le_sum fun j _ => (ncard_union_le ..).trans (Nat.add_le_add
      ((card_mark _).trans (degree_sp ..)) ((card_mark _).trans (degree_sp ..)))
  obtain ⟨F, ha, hb⟩ := exists_fan (K := ∅) hf hd (by simp only [cuts, mem_ofPred_eq]; sadef)
  exact ⟨_, inferInstance, F, ha, hb⟩

def pv_more (p : Polynomial (Poly n)) (x : BoxSpace (n+1)) : ℝ :=
  (sp p (tl x)).eval (x 0)

namespace Fan

variable {p : κ → Polynomial (Poly n)} (F : Fan ι (cuts p))

def expanded (τ : MapBox n) (i : ι) (j : κ) (x : BoxSpace (n+1)) : ℝ[X] :=
  let y := τ (tl x)
  shift (sp (p j) y) (F.a i y) (F.b i y * x 0)

lemma eval_expanded (τ i j x) :
    (F.expanded τ i j x).eval 1 = pv_more (p j) (F.cyl τ i x) := by
  simp [expanded, shift_eval, pv_more, cyl]

lemma deg_expanded (τ i j x) :
    (F.expanded τ i j x).natDegree ≤ (p j).natDegree :=
  (shift_degree ..).trans (degree_sp ..)

lemma firm_expanded {τ i} (hi : F.Live τ i) (j) {x} (hx : x ∈ box) :
    Firm (F.expanded τ i j x) 2 := by
  let y := τ (tl x)
  have hf (z) (hz : z ∈ Ioo 0 2) :
      F.a i y + F.b i y * x 0 * z ∉ cuts p y := by
    rw [mul_assoc]
    exact (F.good y i (hi _ (tl_maps hx)) _
      ⟨mul_pos (box_pos hx _) hz.1,
       (mul_lt_of_lt_one_left hz.1 (mem_box.mp hx _).2).trans hz.2⟩).2
  apply firm_shift
  · intro z hz he
    by_contra hn
    exact hf z hz ⟨j, .inl ⟨hn, he⟩⟩
  · rw [deriv_sp]
    intro z hz he
    by_contra hn
    exact hf z hz ⟨j, .inr ⟨hn, he⟩⟩

structure GoodBase (τ : MapBox n) : Prop extends F.Base τ where
  taylor (i j) (k : Fin ((p j).natDegree+1)) :
    Ready (fun x => (sp (hasseDeriv k (p j)) (τ x)).eval (F.a i (τ x)))

lemma coeff_ready {τ} (h : F.GoodBase τ) (i j) (k : Fin ((p j).natDegree+1)) :
    Ready (fun x => (F.expanded τ i j x).coeff k) := by
  simp only [expanded, shift_coeff, hasse_sp]
  exact (h.taylor i j k).tail.mul (((h.rb i).tail.mul (Ready.coord 0)).pow _)

variable [Finite ι] [Finite κ]

lemma split_base (ih : Complete n) (ha : ∀ i, SA ∅ (F.a i)) (hb : ∀ i, SA ∅ (F.b i)) :
    Split box F.GoodBase := by
  let I := ι ⊕ ι ⊕ (ι × Σ j, Fin ((p j).natDegree+1))
  let f : I → BoxSpace n → ℝ :=
    Sum.elim F.a (Sum.elim F.b (fun t x =>
      (sp (hasseDeriv t.2.2 (p t.2.1)) x).eval (F.a t.1 x)))
  have hs : ∀ k, SA ∅ (f k) := by
    rintro (i|i|t)
    · exact ha i
    · exact hb i
    · simp only [f, Sum.elim_inr]
      sadef
  apply (ih f hs).mono
  rintro τ ht hm ⟨hj, h⟩
  exact ⟨⟨ht, hm, hj, fun i => h (.inl i), fun i => h (.inr (.inl i))⟩,
    fun i j k => h (.inr (.inr (i, ⟨j, k⟩)))⟩

end Fan

lemma cylinder [Finite κ] (p : κ → Polynomial (Poly n)) (ih : Complete n) :
    Split box fun τ => Ready (jac τ) ∧ ∀ j, Ready (pv_more (p j) ∘ τ) := by
  obtain ⟨ι, _, F, ha, hb⟩ := fan_cuts p
  obtain ⟨ν, _, t, ht, h⟩ := F.split_base ih ha hb
  have hc := F.cyl_cover ha hb ht (fun k => (h k).toBase)
  apply hc.split
  rintro ⟨⟨k, i⟩, hi⟩
  apply (split_eval (F.deg_expanded (t k) i) (F.coeff_ready (h k) i)
    (fun j _ hx => F.firm_expanded hi j hx)).mono
  rintro σ _ _ ⟨hs, hr⟩
  exact ⟨hs.jac_comp (hc.chart ⟨(k, i), hi⟩) ((h k).toBase.ready_jac i),
    fun j => (hr j).congr fun x _ => F.eval_expanded ..⟩

/-- Rectilinearization in all dimensions, via a joint induction for arbitrary
semialgebraic and for polynomial functions. -/
theorem complete [SA.QE] (n : ℕ) : Complete n := by
  induction n with
  | zero => exact complete_zero
  | succ n ih =>
    apply complete_of_poly
    intro ι _ p
    let q := fun i => MvPolynomial.finSuccEquiv ℚ n (p i)
    apply (cylinder q ih).mono
    rintro τ _ _ ⟨hj, h⟩
    refine ⟨hj, fun i => (h i).congr ?_⟩
    intro x _
    exact (sp_cons _ _ _).trans (congrArg (pv (p i)) (join_tl _))

end OAI.NumberTheory.Transcendence.Rect
