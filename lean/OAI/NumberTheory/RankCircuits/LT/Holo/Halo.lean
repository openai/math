module
public import OAI.NumberTheory.RankCircuits.LT.Amp.Mirror
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp
open Filter Topology
open scoped BigOperators
open scoped Classical
open Finset

@[expose] public section

structure Arc {X : Type*} [TopologicalSpace X] (m : X → X → X)
    (A : Amp X) (P : (X → ℂ) → Prop) : Prop where
  bound : ∃ C, IsCompact C ∧ A.Bound 1 C
  mirror : A.mirror = A
  mass : A (fun _ => 1) = 1
  shift : ∀ {f}, Continuous f → P f → ∀ g : X, A (fun x => f (m g x)) = A f
  pos : ∀ {f}, Continuous f → P f → (∀ x, 0 ≤ (f x).re) →
    (∃ x, 0 < (f x).re) → 0 < (A f).re
  nonneg : ∀ {f}, Continuous f → (∀ x, 0 ≤ (f x).re) → 0 ≤ (A f).re

abbrev Halo {X : Type*} [Mul X] [TopologicalSpace X] (A : Amp X) (P : (X → ℂ) → Prop) : Prop := @Arc X _ (· * ·) A P
abbrev Holo {X : Type*} [Add X] [TopologicalSpace X] (A : Amp X) (P : (X → ℂ) → Prop) : Prop := @Arc X _ (· + ·) A P

end

variable {X : Type*} [CommGroup X]

lemma eb {I : Type} [Fintype I] [Nonempty I] {f : I → ℂ} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖𝔼 i, f i‖ ≤ B :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun i _ => h i)

lemma cube (n : ℕ) (s : Finset X) :
    ∃ (I : Type) (_ : Nonempty I) (_ : Fintype I) (r : I → X),
      ∀ x ∈ s, ∀ (f : X → ℂ) B, (∀ y, ‖f y‖ ≤ B) →
        ‖𝔼 i, (f (x * r i) - f (r i))‖ ≤ (B+B)/↑(n+1) := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨Unit, inferInstance, inferInstance, 1, by simp⟩
  | @insert g s _ ih =>
      obtain ⟨I, hI, eI, r, h⟩ := ih
      refine ⟨Fin (n+1) × I, inferInstance, inferInstance, fun i => g^i.1.val * r i.2, ?_⟩
      intro x hx f B hb
      rw [← univ_product_univ, expect_product]
      rcases mem_insert.mp hx with rfl|hx
      · rw [expect_comm]; apply eb; intro i
        simp only [← mul_assoc, ← pow_succ']
        rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
        rw [Fin.sum_univ_eq_sum_range (fun k => f (x^(k+1) * r i) - f (x^k * r i)), sum_range_sub (fun k => f (x^k * r i))]
        rw [norm_div, Complex.norm_natCast]
        gcongr
        exact (norm_sub_le ..).trans (add_le_add (hb _) (hb _))
      apply eb; intro i; simp only [mul_left_comm x (g^i.val)]
      exact h x hx _ _ (fun _ => hb _)

variable [TopologicalSpace X] [IsTopologicalGroup X]

public lemma exists_halo {P : (X → ℂ) → Prop}
    (C : Set X) (hc : IsCompact C)
    (cover : ∀ x, ∃ y ∈ C, ∀ f, P f → ∀ z, f (z*x)=f (z*y)) :
    ∃ A : Amp X, A.Halo P := by
  choose p hp he using cover
  let D := ℕ × Finset X
  choose I hI eI r hr using fun d : D => cube d.1 d.2
  let l := Ultrafilter.of (atTop (α := D))
  let m (f : X → ℂ) (d : D) := 𝔼 i, f (p (r d i))
  have bnd {f : X → ℂ} (hf : Continuous f) :=
    hc.exists_bound_of_continuousOn hf.continuousOn
  have conv (f) (hf : Continuous f) : ∃ z, Tendsto (m f) l (𝓝 z) := by
    obtain ⟨B, hB⟩ := bnd hf
    have u (d) : m f d ∈ Metric.closedBall 0 B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact eb fun _ => hB _ (hp _)
    obtain ⟨z, _, e⟩ := (isCompact_closedBall (0:ℂ) B).ultrafilter_le_nhds (l.map (m f))
      (le_principal_iff.mpr (show _ ∈ Filter.map _ _ from mem_map.mpr
        (Eventually.of_forall u)))
    exact ⟨z, e⟩
  choose! Z hZ using conv
  have bd : Estimate Z 1 C := by
    refine ⟨zero_le_one, ?_⟩
    intro _ hf B _ hB; rw [one_mul]
    exact le_of_tendsto (hZ _ hf).norm (Eventually.of_forall fun d => eb fun _ => hB _ (hp _))
  let A := build Z (by
    refine ⟨?_, ?_, 1, C, hc, bd⟩
    · intro _ _ hf hg; apply tendsto_nhds_unique (hZ _ (by fun_prop))
      simpa only [m, expect_add_distrib] using (hZ _ hf).add (hZ _ hg)
    · intro c _ hf; apply tendsto_nhds_unique (hZ _ (by fun_prop))
      simpa only [m, ← mul_expect] using (hZ _ hf).const_mul c)
  have hA {f} (hf : Continuous f) : Tendsto (m f) l (𝓝 (A f)) := by
    rw [show A f = Z f from build_apply _ hf]
    exact hZ _ hf
  have shift {f} (hf : Continuous f) (hP : P f) (g) :
      A (fun x => f (g*x)) = A f := by
    obtain ⟨B, hB⟩ := bnd hf
    have left (d) : m (fun x => f (g*x)) d = 𝔼 i, f (g*r d i) :=
      by simp only [m, ← he _ f hP g]
    have e (x) : f (p x) = f x := by simpa using (he x f hP 1).symm
    have ht : Tendsto (fun d : D => d.1+1) l (atTop (α := ℕ)) := by
      rw [tendsto_atTop]
      intro n
      apply Ultrafilter.of_le
      filter_upwards [eventually_ge_atTop ((n, ∅): D)] with d hd
      exact hd.1.trans (Nat.le_succ _)
    apply sub_eq_zero.mp; apply norm_le_zero_iff.mp
    apply le_of_tendsto_of_tendsto
      ((hA (by fun_prop)).sub (hA hf)).norm
      (tendsto_const_nhds.div_atTop (a := B+B) (tendsto_natCast_atTop_atTop.comp ht))
    apply Ultrafilter.of_le
    filter_upwards [eventually_ge_atTop ((0, {g}):D)] with d hd
    rw [left]
    simp only [m, e, ← expect_sub_distrib]
    refine hr d g (hd.2 (mem_singleton_self _)) f B fun y => ?_
    rw [← e y]; exact hB _ (hp _)
  refine ⟨A, ⟨C, hc, zero_le_one, ?_⟩, ?_, ?_, shift, ?_, ?_⟩
  · intro _ hf B hB hh; rw [show A _ = _ from build_apply _ hf]
    exact bd.le hf hB hh
  · ext f hf; rw [mirror_apply _ hf]; symm
    apply tendsto_nhds_unique (hA hf)
    simpa only [m, expect_eq_sum_div_card, star_div₀, star_sum, star_natCast, star_star] using (hA hf.star).star
  · apply tendsto_nhds_unique (hA continuous_const)
    simp [m]
  · intro f hf hP hn h
    obtain ⟨x, hx⟩ := h
    obtain ⟨b, hb, hx⟩ := exists_between hx
    obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun g => {y | b < (f (g*y)).re})
      (fun _ => isOpen_lt continuous_const (by fun_prop))
      (fun y _ => Set.mem_iUnion.mpr ⟨x*y⁻¹, by simp [hx]⟩)
    by_contra! hang
    let F (y) := ∑ g ∈ s, f (g*y)
    have hy y (yc : y ∈ C) : b ≤ (F y).re := by
      obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.mp (hs yc)
      unfold F; rw [Complex.re_sum]
      exact le_trans (show b < (f (g*y)).re from h).le (single_le_sum (fun g _ => hn (g*y)) hg)
    have hpos : b ≤ (A F).re := by
      apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
        (hA (by unfold F; fun_prop)))
      apply Eventually.of_forall; intro d
      simp only [Function.comp_apply, m, Complex.re_expect]
      exact le_expect univ_nonempty fun _ _ => hy _ (hp _)
    apply (hb.trans_le hpos).not_ge
    unfold F
    rw [eval_sum (F := fun g x => f (g*x)) _ _ (fun _ _ => by fun_prop), Complex.re_sum]
    exact sum_nonpos fun g _ => by rw [shift hf hP]; exact hang
  · intro f hf hp
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hA hf))
    apply Eventually.of_forall; intro d
    simp only [Function.comp_apply, m, Complex.re_expect]
    exact le_expect univ_nonempty fun _ _ => hp _

public lemma exists_holo {Y : Type*} [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {P : (Y → ℂ) → Prop}
    (C : Set Y) (hc : IsCompact C)
    (cover : ∀ x, ∃ y ∈ C, ∀ f, P f → ∀ z, f (z+x)=f (z+y)) :
    ∃ A : Amp Y, A.Holo P :=
  exists_halo (X := Multiplicative Y) (P := P) C hc cover
