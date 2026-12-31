module

public import OAI.NumberTheory.Langlands.Tower.SplitExtension.Orbit
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Classical points of the splitting cover

Root bounds and properness of projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open _root_.Polynomial Filter Topology

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {C : Type} [NormedField C] {X : Type}

private theorem tendsto_of_poly [IsAlgClosed C] {u : Ultrafilter X} {f : X → C}
    {p : Polynomial C} (pm : p.Monic)
    (ht : Tendsto (fun x => p.eval (f x)) u (𝓝 0)) :
    ∃ a, Tendsto f u (𝓝 a) := by
  by_contra! h
  have sep (a : C) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in u, ε ≤ ‖f x - a‖ := by
    specialize h a
    rw [Metric.tendsto_nhds] at h
    obtain ⟨ε, εpos, hε⟩ := not_forall₂.mp h
    have : ∀ᶠ x in u, ¬ dist (f x) a < ε := Ultrafilter.compl_mem_iff_notMem.mpr hε
    simp only [not_lt, dist_eq_norm] at this
    exact ⟨ε, εpos, this⟩
  have prod (s : Multiset C) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in u, ε ≤ ‖(s.map fun a => f x - a).prod‖ := by
    induction s using Multiset.induction with
    | empty => exact ⟨1, one_pos, by simp⟩
    | cons a s ih =>
      obtain ⟨ε, he, hs⟩ := ih
      obtain ⟨δ, hd, ha⟩ := sep a
      refine ⟨_, mul_pos hd he, (ha.and hs).mono fun x hx => ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul hx.1 hx.2 he.le (norm_nonneg _)
  obtain ⟨ε, he, hs⟩ := prod p.roots
  simp_rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic pm] at ht
  exact (not_le_of_gt he) (by simpa using ge_of_tendsto ht.norm hs)

private theorem poly_converge [IsAlgClosed C] (φ : X → A →+* C) {u : Ultrafilter X}
    (z : A →+* C) (hz : ∀ a, Tendsto (fun x => φ x a) u (𝓝 (z a)))
    {f : X → C} (fb : ∃ M, ∀ x, ‖f x‖ ≤ M)
    {p : A[X]} (pm : p.Monic) (hp : ∀ x, (p.map (φ x)).eval (f x) = 0) :
    ∃ c, Tendsto f u (𝓝 c) := by
  have diff (q : A[X]) :
      Tendsto (fun x => (q.map z).eval (f x) - (q.map (φ x)).eval (f x)) u (𝓝 0) := by
    induction q using Polynomial.induction_on with
    | C a =>
      simp only [map_C, eval_C]
      simpa only [sub_self] using (tendsto_const_nhds (x := z a)).sub (hz a)
    | add q r hq hr =>
      simp only [Polynomial.map_add, eval_add]
      simpa only [zero_add, sub_add_sub_comm] using hq.add hr
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc]
      simp only [Polynomial.map_mul, map_X, eval_mul, eval_X, ← sub_mul] at ih ⊢
      obtain ⟨M, hM⟩ := fb
      exact ih.zero_mul_isBoundedUnder_le
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hM))
  apply tendsto_of_poly (pm.map z)
  simpa only [hp, sub_zero] using diff p

open scoped NNReal in
private theorem poly_bound (φ : X → A →+* C)
    (hb : ∀ a, ∃ M, ∀ x, ‖φ x a‖ ≤ M)
    {f : X → C} {p : A[X]} (pm : p.Monic)
    (hp : ∀ x, (p.map (φ x)).eval (f x) = 0) :
    ∃ M, ∀ x, ‖f x‖ ≤ M := by
  choose M hM using hb
  let m := (Finset.range p.natDegree).sup fun i => (M (p.coeff i)).toNNReal
  refine ⟨↑(m + 1), fun x => ?_⟩
  change (‖f x‖₊ : ℝ) ≤ _
  rw [NNReal.coe_le_coe]
  refine (IsRoot.norm_lt_cauchyBound (pm.map _).ne_zero (hp x)).le.trans ?_
  rw [cauchyBound, (pm.map _).leadingCoeff, nnnorm_one, div_one, pm.natDegree_map]
  unfold m
  gcongr with i
  rw [coeff_map]
  exact NNReal.coe_le_coe.mp ((hM _ x).trans (Real.le_coe_toNNReal _))

variable (B) in
structure Pt (φ : X → A →+* C) where
  base : X
  eval : B →+* C
  over : ∀ a, eval (algebraMap A B a) = φ base a

variable {φ : X → A →+* C}

namespace Pt

def embed (x : Pt B φ) : X × (B → C) := (x.base, x.eval)

section
variable [UniformSpace X]

instance : UniformSpace (Pt B φ) := UniformSpace.comap embed inferInstance

theorem inducing : IsUniformInducing (embed : Pt B φ → _) := ⟨rfl⟩

theorem uniform_eval (b : B) : UniformContinuous (fun x : Pt B φ => x.eval b) :=
  (Pi.uniformContinuous_proj (fun _ : B => C) b).comp
    (uniformContinuous_snd.comp inducing.uniformContinuous)

instance [T2Space X] : T2Space (Pt B φ) := by
  refine IsEmbedding.t2Space (f := embed) ⟨inducing.isInducing, ?_⟩
  rintro ⟨x, f, hx⟩ ⟨y, g, hy⟩ h
  have : x = y := congrArg Prod.fst h
  have : f = g := DFunLike.coe_injective (congrArg Prod.snd h)
  subst_vars; rfl

end

variable [IsAlgClosed C] (h : SplitExtension A B)
include h

theorem surj : Function.Surjective (base : Pt B φ → X) := by
  intro x
  have := h.integral
  obtain ⟨y, hy⟩ := lift_integral_point h.faithful (φ x)
  exact ⟨⟨x, y, hy⟩, rfl⟩

theorem bounded (hb : ∀ a, ∃ M, ∀ x, ‖φ x a‖ ≤ M) (b : B) :
    ∃ M, ∀ x : Pt B φ, ‖x.eval b‖ ≤ M := by
  obtain ⟨p, pm, hp⟩ := h.orbitPolynomial b
  refine poly_bound (fun x => φ x.base) ?_ pm
    (fun x => (hp _ _).mpr ⟨x.eval, x.over, rfl⟩)
  exact fun a => (hb a).imp (fun _ ha x => ha x.base)

theorem proper [UniformSpace X]
    (hb : ∀ a, ∃ M, ∀ x, ‖φ x a‖ ≤ M)
    (hc : ∀ a, Continuous (fun x => φ x a)) :
    IsProperMap (base : Pt B φ → X) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨(uniformContinuous_fst.comp inducing.uniformContinuous).continuous, ?_⟩
  intro u x hx
  have tends (a : A) : Tendsto (fun y : Pt B φ => φ y.base a) u (𝓝 (φ x a)) :=
    ((hc a).tendsto x).comp hx
  have lim (b : B) : ∃ c, Tendsto (fun y : Pt B φ => y.eval b) u (𝓝 c) := by
    obtain ⟨p, pm, hp⟩ := h.orbitPolynomial b
    exact poly_converge _ _ tends (bounded h hb b) pm
      (fun y => (hp _ _).mpr ⟨y.eval, y.over, rfl⟩)
  choose f hf using lim
  let g : B →+* C :=
    { toFun := f
      map_zero' := tendsto_nhds_unique (hf _) (by simp)
      map_one' := tendsto_nhds_unique (hf _) (by simp)
      map_add' := fun a b => tendsto_nhds_unique (hf _)
        (by simpa only [map_add] using (hf a).add (hf b))
      map_mul' := fun a b => tendsto_nhds_unique (hf _)
        (by simpa only [map_mul] using (hf a).mul (hf b)) }
  have hg (a : A) : g (algebraMap A B a) = φ x a :=
    tendsto_nhds_unique (hf _) (by simpa only [over] using tends a)
  refine ⟨⟨x, g, hg⟩, rfl, tendsto_id'.mp (inducing.isInducing.tendsto_nhds_iff.mpr ?_)⟩
  exact hx.prodMk_nhds (tendsto_pi_nhds.mpr hf)

end Pt

end OAI.NumberTheory.Langlands.Tower
