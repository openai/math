module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Cylinder
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Certificates of integrability (and non-integrability)

Besides settling convergence, positive certificates express the integral
as a finite sum of integrals on the unit cube. Each integrand comes with
its presentation via an implicit function system, with a regular solution
on the closed cube.

The conditions in these certificates are chosen to admit decision
using the theory of real closed fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo
open scoped ContDiff

variable {n : ℕ}

/-- Pullback with change-of-variables factor. -/
def pulling (f : BoxSpace n → ℝ) (τ : MapBox n) (x : BoxSpace n) : ℝ :=
  |jac τ x| * f (τ x)

/-- Conditions on the chart maps that are needed for integrating. -/
def Param (τ : MapBox n) : Prop :=
  (∀ x ∈ box, DifferentiableAt ℝ τ x) ∧ InjOn τ box

lemma Chart.param {τ : MapBox n} (h : Chart τ) : Param τ :=
  ⟨fun _ hx => h.deriv hx, h.inj⟩

/-- Data for one cube integral. -/
structure Leaf (n : ℕ) where
  m : ℕ
  p : Eqns n m
  y : BoxSpace n → BoxSpace m
  row : Fin m

def Leaf.valid (l : Leaf n) : Prop :=
  ContinuousOn l.y tile ∧ ∀ x ∈ tile, PolyImplicit.Solution l.p x (l.y x)

def Leaf.val (l : Leaf n) (x : BoxSpace n) : ℝ := l.y x l.row

lemma Leaf.cont {l : Leaf n} (h : l.valid) : ContinuousOn l.val tile :=
  continuousOn_pi.mp h.1 _

/-- A positive certificate for f uses finitely many successful charts. -/
def Pass (f : BoxSpace n → ℝ) {ι : Type} (t : ι → MapBox n) (l : ι → Leaf n) : Prop :=
  (∀ i, Param (t i) ∧ (l i).valid ∧ EqOn (pulling f (t i)) (l i).val box) ∧
  Pairwise (Function.onFun Disjoint fun i => t i '' box) ∧
  Dense (⋃ i, t i '' box)

/-- A negative certificate for f uses a single chart displaying a pole. -/
def Fail (f : BoxSpace n → ℝ) (τ : MapBox n) : Prop :=
  Param τ ∧ Pole (pulling f τ)

/-! ## From the cube to Euclidean space -/

def stretch (x : ℝ) : ℝ := (1-x)⁻¹ - x⁻¹

def stretchSlope (x : ℝ) : ℝ := ((1-x)^2)⁻¹ + (x^2)⁻¹

lemma stretch_deriv {x} (hx : x ∈ Ioo (0:ℝ) 1) : deriv stretch x = stretchSlope x := by
  have h₀ := hx.1.ne'
  have h₁ := (sub_pos.mpr hx.2).ne'
  unfold stretch stretchSlope
  simpa [div_eq_mul_inv] using!
    ((((hasDerivAt_id' x).const_sub 1).inv h₁).sub ((hasDerivAt_id' x).inv h₀)).deriv

lemma stretch_mono : StrictMonoOn stretch (Ioo (0:ℝ) 1) :=
  fun _ hx _ hy h => sub_lt_sub
    (inv_strictAnti₀ (sub_pos.mpr hy.2) (sub_lt_sub_left h _))
    (inv_strictAnti₀ hx.1 h)

lemma stretch_surj (z : ℝ) : ∃ x ∈ Ioo (0:ℝ) 1, stretch x = z := by
  let p (x : ℝ) := x - (1-x) - z*x*(1-x)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo zero_le_one (f := p)
    (by unfold p; fun_prop) (show 0 ∈ Ioo (p 0) (p 1) by norm_num [p])
  refine ⟨x, hx, ?_⟩
  have := hx.1
  have := sub_pos.mpr hx.2
  unfold stretch
  field_simp
  unfold p at he
  linarith

def wide (x : BoxSpace n) : BoxSpace n := fun i => stretch (x i)

def wideSlope (x : BoxSpace n) : ℝ := ∏ i, stretchSlope (x i)

@[sadef] lemma wide_sa : SA ∅ (@wide n) := by unfold wide stretch; sadef

lemma wide_smooth : ContDiffOn ℝ ω (@wide n) box := by
  refine contDiffOn_pi.mpr fun i => ?_
  exact (((contDiffOn_const.sub (Ready.coord i).smooth).inv
    (fun _ hx => (sub_pos.mpr (mem_box.mp hx i).2).ne')).sub
    ((Ready.coord i).smooth.inv (fun _ hx => (box_pos hx i).ne')))

lemma wide_jac {x : BoxSpace n} (hx : x ∈ box) : jac wide x = wideSlope x := by
  unfold wide
  rw [jac_coordwise (fun _ => stretch) ((wide_smooth.contDiffAt
    (open_box.mem_nhds hx)).differentiableAt (by simp))]
  exact Finset.prod_congr rfl fun i _ => stretch_deriv (mem_box.mp hx i)

lemma wide_chart : Chart (@wide n) where
  sa := wide_sa
  smooth := wide_smooth
  ne x hx := by
    rw [wide_jac hx]
    refine (Finset.prod_pos ?_).ne'
    intro i _
    have := box_pos hx i
    unfold stretchSlope
    positivity
  inj := fun x hx y hy e => funext fun i =>
    stretch_mono.injOn (mem_box.mp hx i) (mem_box.mp hy i) (congrFun e i)

lemma wide_image : (@wide n) '' box = univ := by
  refine eq_univ_of_forall fun y => ?_
  choose x hx he using fun i => stretch_surj (y i)
  exact ⟨x, mem_box.mpr hx, funext he⟩

lemma split_world {P : MapBox n → Prop}
    (h : Split box (fun σ => P (wide ∘ σ))) : Split univ P :=
  (@Split.bind n univ (fun τ => τ = wide) P
    (Split.single wide_chart wide_image rfl)) (by rintro _ _ _ rfl; exact h)

lemma split_pulling [SA.QE] {f : BoxSpace n → ℝ} (hf : SA ∅ f) :
    Split univ (fun τ => Ready (pulling f τ)) := by
  apply split_world
  let g (x : BoxSpace n) := |wideSlope x| * f (wide x)
  have hg : SA ∅ g := by unfold g wideSlope stretchSlope; sadef
  apply (complete n (fun _ : Unit => g) (fun _ => hg)).mono
  rintro σ hs hm ⟨hj, hr⟩
  refine (hj.abs.mul (hr ())).congr (fun x hx => ?_)
  simp only [Function.comp_apply, g, pulling]
  rw [wide_chart.jac_comp hs hm hx, wide_jac (hm hx), abs_mul]
  ring

/-! ## SA leaves -/

@[sadef] lemma sa_tile : SA ∅ (fun x => x ∈ @tile n) := by
  simp only [mem_tile, mem_Icc]
  sadef

@[sadef] lemma sa_box : SA ∅ (fun x => x ∈ @box n) := by
  simp only [mem_box, mem_Ioo]
  sadef

private lemma sa_shrink {ι : Type} [Fintype ι] {s U : Set (ι → ℝ)}
    (hs : IsCompact s) (hU : IsOpen U) (h : s ⊆ U) :
    ∃ t, SA ∅ (fun x => x ∈ t) ∧ s ⊆ t ∧ t ⊆ U := by
  have H (x : s) : ∃ v, IsOpen v ∧ x.val ∈ v ∧ v ⊆ U ∧ SA ∅ (fun y => y ∈ v) := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU _ (h x.property)
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (half_pos hε)
    have hd : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨q, hq⟩ := hd.exists_dist_lt x.val hr
    refine ⟨Metric.ball _ r, Metric.isOpen_ball, hq, ?_, ?_⟩
    · exact fun y hy => hb ((dist_triangle_right y x.val _).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hy) hq).trans (by linarith)))
    · simp only [Metric.mem_ball]; sadef
  choose v hv hx hsub hsa using H
  obtain ⟨b, hb⟩ := hs.elim_finite_subcover v hv
    (fun x hxs => mem_iUnion.mpr ⟨⟨x, hxs⟩, hx _⟩)
  rw [← Finset.set_biUnion_coe, biUnion_eq_iUnion] at hb
  refine ⟨_, ?_, hb, iUnion_subset fun _ => hsub _⟩
  simp only [mem_iUnion]
  sadef

variable {m : ℕ}

lemma sa_solution (p : Eqns n m) :
    SA ∅ (fun t : BoxSpace n × BoxSpace m => PolyImplicit.Solution p t.1 t.2) := by
  have he : SA ∅ (fun t : BoxSpace n × BoxSpace m => Sum.elim t.1 t.2) :=
    SA.pi (by rintro (i|j) <;> simp <;> sadef)
  have hp (q : MvPolynomial (Fin n ⊕ Fin m) ℚ) :
      SA ∅ (fun t : BoxSpace n × BoxSpace m => MvPolynomial.aeval (Sum.elim t.1 t.2) q) :=
    SA.mv_aeval _ he (fun _ => SA.ratCast _)
  unfold PolyImplicit.Solution PolyImplicit.jac
  simp only [Matrix.det_apply', Matrix.of_apply]
  sadef

lemma System.exists_sa (S : System n) : ∃ f, SA ∅ f ∧ EqOn f S.y tile := by
  classical
  let g x := Sum.elim x (S.y x)
  have hc : IsCompact (g '' tile) := by
    apply compact_tile.image_of_continuousOn
    refine continuousOn_pi.mpr ?_
    rintro (i|j)
    · exact (continuous_apply _).continuousOn
    · exact continuousOn_pi.mp S.cont j
  obtain ⟨U, hU, hsub, huniq⟩ := PolyImplicit.exists_uniq_nbhd compact_tile S.cont S.sol
  obtain ⟨t, ht, hst, htu⟩ := sa_shrink hc hU (image_subset_iff.mpr hsub)
  have hsol := sa_solution S.p
  have he : SA ∅ (fun z : BoxSpace n × BoxSpace S.m => Sum.elim z.1 z.2) :=
    SA.pi (by rintro (i|j) <;> simp <;> sadef)
  refine ⟨tile.indicator S.y, ?_, (fun _ hx => indicator_of_mem hx _)⟩
  refine SA.of_unique (p := fun x y =>
    (x ∈ tile → Sum.elim x y ∈ t ∧ PolyImplicit.Solution S.p x y) ∧
    (x ∉ tile → y = 0)) (by sadef) ?_ ?_
  · exact fun x => ⟨fun hx => by
      rw [indicator_of_mem hx]; exact ⟨hst ⟨_, hx, rfl⟩, S.sol x hx⟩,
      fun hx => indicator_of_notMem hx _⟩
  · intro x y h
    by_cases hx : x ∈ tile
    · rw [indicator_of_mem hx]
      exact huniq x _ _ (hsub _ hx) (htu (h.1 hx).1) (S.sol _ hx) (h.1 hx).2
    · rw [indicator_of_notMem hx, h.2 hx]

lemma Ready.leaf_or_pole {f : BoxSpace n → ℝ} (hf : Ready f) :
    (∃ l : Leaf n, SA ∅ l.y ∧ l.valid ∧ EqOn f l.val box) ∨ Pole f := by
  rcases hf.gate_or_pole with ⟨g, hg, he⟩ | hp
  · obtain ⟨S, i, rfl⟩ := hg.system
    obtain ⟨y, hy, hey⟩ := S.exists_sa
    left
    refine ⟨⟨S.m, S.p, y, i⟩, hy, ⟨S.cont.congr hey, ?_⟩, ?_⟩
    · exact fun x hx => show PolyImplicit.Solution S.p x (y x) from hey hx ▸ S.sol x hx
    · exact fun x hx => (he hx).trans (congrFun (hey (box_tile hx)).symm i)
  · exact .inr hp

/-- Every semialgebraic integrand has a semialgebraic certificate,
positive or negative. -/
theorem certificates [SA.QE] {f : BoxSpace n → ℝ} (hf : SA ∅ f) :
    (∃ (k : ℕ) (t : Fin k → MapBox n) (l : Fin k → Leaf n),
      (∀ i, SA ∅ (t i)) ∧ (∀ i, SA ∅ (l i).y) ∧ Pass f t l) ∨
    ∃ τ, SA ∅ τ ∧ Fail f τ := by
  obtain ⟨ι, hfin, t, hc, hr⟩ := split_pulling hf
  by_cases h : ∃ i, Pole (pulling f (t i))
  · obtain ⟨i, h⟩ := h
    exact .inr ⟨_, (hc.chart i).sa, (hc.chart i).param, h⟩
  choose l hs hv he using fun i =>
    (hr i).leaf_or_pole.resolve_right (fun hp => h ⟨i, hp⟩)
  let e := (Finite.equivFin ι).symm
  left
  refine ⟨_, (fun i => t (e i)), (fun i => l (e i)), (fun i => (hc.chart _).sa), (fun i => hs _),
    (fun i => ⟨(hc.chart _).param, hv _, he _⟩),
    (fun i j hij => hc.disjoint (e.injective.ne hij)), ?_⟩
  rw [e.surjective.iUnion_comp (fun j => t j '' box)]
  exact fun x => hc.dense (mem_univ x)

end OAI.NumberTheory.Transcendence.Rect
