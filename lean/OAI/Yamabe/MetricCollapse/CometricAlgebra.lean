module

public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.Manifolds.Gram.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
Pushforwards, pullbacks, products and inversion of positive cometrics.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public noncomputable section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology ContinuousLinearMap
open scoped Yamabe.NormedInstances

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Cometric

/-! ## Pushforward and change of coordinates -/

lemma push_apply (q : Cometric E) (L : E →L[ℝ] F) (u : F →L[ℝ] ℝ) :
    q.push L u = L (q (u ∘L L)) := rfl

@[simp] lemma rankOne_apply (v : E) (u : E →L[ℝ] ℝ) :
    rankOne v u = u v • v := rfl

@[simp] lemma push_zero (L : E →L[ℝ] F) :
    push L 0 = 0 := by ext; simp [push_apply]

lemma push_add (q r : Cometric E) (L : E →L[ℝ] F) :
    push L (q + r) = q.push L + r.push L := by ext; simp [push_apply]

lemma push_sub (q r : Cometric E) (L : E →L[ℝ] F) :
    push L (q - r) = q.push L - r.push L := by ext; simp [push_apply]

lemma push_smul (q : Cometric E) (L : E →L[ℝ] F) (a : ℝ) :
    push L (a • q) = a • q.push L := by ext; simp [push_apply]

@[simp] lemma push_id (q : Cometric E) :
    q.push (.id ℝ E) = q := rfl

lemma push_push (q : Cometric E) (L : E →L[ℝ] F) (M : F →L[ℝ] G) :
    (q.push L).push M = q.push (M ∘L L) := rfl

@[simp] lemma pull_zero (L : E →L[ℝ] F) :
    pull L 0 = 0 := push_zero _

lemma pull_add (q r : Cometric F) (L : E →L[ℝ] F) :
    pull L (q + r) = q.pull L + r.pull L := push_add ..

lemma pull_smul (q : Cometric F) (L : E →L[ℝ] F) (a : ℝ) :
    pull L (a • q) = a • q.pull L := push_smul ..

@[simp] lemma pull_id (q : Cometric E) :
    q.pull (.id ℝ E) = q := by rw [pull, inverse_id, push_id]

lemma pull_pull (q : Cometric G) {L : E →L[ℝ] F} {M : F →L[ℝ] G} (hM : M.IsInvertible) :
    (q.pull M).pull L = q.pull (M ∘L L) := by
  rw [pull, pull, pull, push_push, hM.inverse_comp_of_left]

lemma push_pull (q : Cometric F) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.pull L).push L = q := by rw [pull, push_push, hL.self_comp_inverse, push_id]

lemma pull_push (q : Cometric E) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.push L).pull L = q := by rw [pull, push_push, hL.inverse_comp_self, push_id]

lemma push_cross (q : Cometric E) (r : Cometric F) (L : E →L[ℝ] G) (M : F →L[ℝ] H) :
    (q.cross r).push (L.prodMap M) = (q.push L).cross (r.push M) := by
  simp only [cross, push_add, push_push]
  refine congrArg₂ (· + ·) (congrArg (push · q) ?_) (congrArg (push · r) ?_) <;>
    ext <;> simp

lemma pull_cross (q : Cometric G) (r : Cometric H) {L : E →L[ℝ] G} {M : F →L[ℝ] H}
    (hL : L.IsInvertible) (hM : M.IsInvertible) :
    (q.cross r).pull (L.prodMap M) = (q.pull L).cross (r.pull M) := by
  have h : (L.prodMap M).inverse = L.inverse.prodMap M.inverse := by
    apply inverse_eq <;> ext <;> simp [hL, hM]
  rw [pull, pull, pull, h, push_cross]

lemma smul_push (q : Cometric E) (L : E →L[ℝ] F) (a : ℝ) :
    q.push (a • L) = a ^ 2 • q.push L := by
  ext
  rw [push_apply, comp_smul, map_smul, smul_apply, map_smul, smul_apply, smul_smul, sq]
  rfl

lemma push_rankOne (v : E) (L : E →L[ℝ] F) :
    (rankOne v).push L = rankOne (L v) := by ext; simp [push_apply]

lemma rankOne_smul (v : E) (a : ℝ) :
    rankOne (a • v) = a ^ 2 • rankOne v := by
  simpa [smul_push] using (push_rankOne v (a • .id ℝ E)).symm

lemma cross_apply (q : Cometric E) (r : Cometric F) (u : (E × F) →L[ℝ] ℝ) :
    q.cross r u = (q (u ∘L .inl ℝ E F), r (u ∘L .inr ℝ E F)) := by
  simp [cross, push_apply]

private lemma pair (u : (E × F) →L[ℝ] ℝ) (x : E) (y : F) :
    u (x, y) = (u ∘L .inl ℝ E F) x + (u ∘L .inr ℝ E F) y := by
  simp [← map_add]

lemma metric_push (q : Cometric E) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.push L).metric = q.metric.pull L.inverse := by
  let T := (compL ℝ E F ℝ).flip L
  let S := (compL ℝ F E ℝ).flip L.inverse
  have h : T ∘L S = .id _ _ := by ext; simp [T, S, hL]
  have h' : S ∘L T = .id _ _ := by ext; simp [T, S, hL]
  have ht := IsInvertible.of_inverse h h'
  change (L ∘L q ∘L T).inverse = _
  rw [hL.inverse_comp_of_left, ht.inverse_comp_of_right, inverse_eq h h']
  rfl

lemma metric_pull (q : Cometric F) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.pull L).metric = q.metric.pull L := by
  rw [pull, metric_push _ hL.inverse, hL.inverse_inverse]

lemma metric_cross {q : Cometric E} {r : Cometric F}
    (hq : q.IsInvertible) (hr : r.IsInvertible) :
    (q.cross r).metric = q.metric.cross r.metric := by
  unfold metric
  apply inverse_eq
  · refine ext fun x => ?_
    rw [comp_apply, id_apply, cross_apply]
    have h : Gram.cross q.inverse r.inverse x ∘L .inl ℝ E F = q.inverse x.1 := by
      ext; simp
    have k : Gram.cross q.inverse r.inverse x ∘L .inr ℝ E F = r.inverse x.2 := by
      ext; simp
    rw [h, k, hq.self_apply_inverse, hr.self_apply_inverse]
  · refine ext fun u => ext fun z => ?_
    rw [comp_apply, cross_apply, Gram.cross_apply, hq.inverse_apply_self, hr.inverse_apply_self]
    exact (pair u z.1 z.2).symm

/-! ## Positivity -/

variable {q r : Cometric E}

lemma PositiveDefinite.positiveSemidefinite (hq : q.PositiveDefinite) : q.PositiveSemidefinite where
  symm := hq.symm
  nonneg u := by
    by_cases h : u = 0
    · simp [h]
    · exact (hq.pos h).le

namespace PositiveSemidefinite

lemma zero : PositiveSemidefinite (0 : Cometric E) := by constructor <;> simp

lemma add (hq : q.PositiveSemidefinite) (hr : r.PositiveSemidefinite) : PositiveSemidefinite
    (q + r) where
  symm u v := by simp only [add_apply, map_add, hq.symm u v, hr.symm u v]
  nonneg u := by rw [add_apply, map_add]; exact add_nonneg (hq.nonneg u) (hr.nonneg u)

lemma smul (hq : q.PositiveSemidefinite) {a : ℝ} (ha : 0 ≤ a) : PositiveSemidefinite (a • q) where
  symm u v := by simp only [smul_apply, map_smul, hq.symm u v]
  nonneg u := by rw [smul_apply, map_smul]; exact mul_nonneg ha (hq.nonneg u)

lemma push (hq : q.PositiveSemidefinite) (L : E →L[ℝ] F) : (q.push L).PositiveSemidefinite :=
  ⟨fun u v => hq.symm (u ∘L L) (v ∘L L), fun u => hq.nonneg (u ∘L L)⟩

lemma pull (hq : q.PositiveSemidefinite) (L : F →L[ℝ] E) : (q.pull L).PositiveSemidefinite :=
    hq.push _

lemma cross {r : Cometric F} (hq : q.PositiveSemidefinite) (hr : r.PositiveSemidefinite) :
    (q.cross r).PositiveSemidefinite := (hq.push _).add (hr.push _)

lemma rankOne (v : E) : (rankOne v).PositiveSemidefinite where
  symm := by simp [mul_comm]
  nonneg := by simp [mul_self_nonneg]

end PositiveSemidefinite

namespace PositiveDefinite

lemma add_nonneg (hq : q.PositiveDefinite) (hr : r.PositiveSemidefinite) : PositiveDefinite
    (q + r) where
  symm := (hq.positiveSemidefinite.add hr).symm
  pos {u} hu := by
    rw [add_apply, map_add]
    exact add_pos_of_pos_of_nonneg (hq.pos hu) (hr.nonneg u)

lemma nonneg_add (hq : q.PositiveSemidefinite) (hr : r.PositiveDefinite) : PositiveDefinite (q + r) :=
  add_comm r q ▸ hr.add_nonneg hq

lemma add (hq : q.PositiveDefinite) (hr : r.PositiveDefinite) : PositiveDefinite (q + r) :=
    hq.add_nonneg hr.positiveSemidefinite

lemma smul (hq : q.PositiveDefinite) {a : ℝ} (ha : 0 < a) : PositiveDefinite (a • q) where
  symm := (hq.positiveSemidefinite.smul ha.le).symm
  pos {_} hu := by rw [smul_apply, map_smul]; exact mul_pos ha (hq.pos hu)

lemma push (hq : q.PositiveDefinite) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.push L).PositiveDefinite where
  symm := (hq.positiveSemidefinite.push L).symm
  pos {u} hu := by
    have h : u ∘L L ≠ 0 := by
      intro he
      refine hu (ext fun y => ?_)
      obtain ⟨x, rfl⟩ := hL.surjective y
      change (u ∘L L) x = 0
      rw [he]; rfl
    exact hq.pos h

lemma pull (hq : q.PositiveDefinite) {L : F →L[ℝ] E} (hL : L.IsInvertible) :
    (q.pull L).PositiveDefinite :=
  hq.push hL.inverse

lemma pull_iff {L : F →L[ℝ] E} (hL : L.IsInvertible) :
    (q.pull L).PositiveDefinite ↔ q.PositiveDefinite :=
  ⟨fun h => push_pull q hL ▸ h.push hL, fun h => h.pull hL⟩

lemma cross {r : Cometric F} (hq : q.PositiveDefinite) (hr : r.PositiveDefinite) :
    (q.cross r).PositiveDefinite where
  symm := (hq.positiveSemidefinite.cross hr.positiveSemidefinite).symm
  pos {u} hu := by
    rw [cross_apply, pair]
    by_cases h : u ∘L .inl ℝ E F = 0
    · have k : u ∘L .inr ℝ E F ≠ 0 := by
        intro k
        refine hu (ext ?_)
        rintro ⟨x, y⟩
        rw [pair, h, k]; simp
      exact add_pos_of_nonneg_of_pos (hq.positiveSemidefinite.nonneg _) (hr.pos k)
    · exact add_pos_of_pos_of_nonneg (hq.pos h) (hr.positiveSemidefinite.nonneg _)

end PositiveDefinite

/-! ## Inverting -/

lemma self_le (q : Cometric E) (u : E →L[ℝ] ℝ) :
    u (q u) ≤ ‖q‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖u‖ * ‖q u‖ := (le_abs_self _).trans (u.le_opNorm _)
    _ ≤ ‖u‖ * (‖q‖ * ‖u‖) := mul_le_mul_of_nonneg_left (q.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [mul_left_comm, sq]

section

variable [FiniteDimensional ℝ E]

lemma PositiveDefinite.isInvertible (hq : q.PositiveDefinite) : q.IsInvertible := by
  apply Gram.isInvertible_of_injective
  · rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap_self]
  · refine (injective_iff_map_eq_zero q).mpr fun u hu => ?_
    by_contra h
    exact (hq.pos h).ne' (by rw [hu, map_zero])

lemma PositiveDefinite.metric_apply (hq : q.PositiveDefinite) (u : E →L[ℝ] ℝ) : q.metric (q u) = u :=
  hq.isInvertible.inverse_apply_self u

lemma PositiveDefinite.inverse_metric (hq : q.PositiveDefinite) : q.metric.inverse = q :=
  hq.isInvertible.inverse_inverse

lemma PositiveDefinite.metric (hq : q.PositiveDefinite) : IsGram q.metric where
  symm x y := by
    obtain ⟨u, rfl⟩ := hq.isInvertible.surjective x
    obtain ⟨v, rfl⟩ := hq.isInvertible.surjective y
    rw [hq.metric_apply, hq.metric_apply]; exact hq.symm u v
  pos {x} hx := by
    obtain ⟨u, rfl⟩ := hq.isInvertible.surjective x
    rw [hq.metric_apply]; exact hq.pos (fun h => hx (by rw [h, map_zero]))

/-- Quantitative coercivity, from metric Cauchy–Schwarz. -/
lemma PositiveDefinite.norm_sq_le (hq : q.PositiveDefinite) (u : E →L[ℝ] ℝ) :
    ‖u‖ ^ 2 ≤ ‖q.metric‖ * u (q u) := by
  have h := mul_nonneg (norm_nonneg q.metric) (hq.positiveSemidefinite.nonneg u)
  refine (Real.le_sqrt (norm_nonneg _) h).mp ?_
  refine u.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt h]
  have hcs := hq.metric.sq_le (q u) x
  rw [hq.metric_apply] at hcs
  rw [mul_comm ‖q.metric‖, mul_assoc, sq ‖x‖, ← mul_assoc ‖q.metric‖]
  exact hcs.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (q.metric.le_opNorm₂ x x)) (hq.positiveSemidefinite.nonneg _))

lemma PositiveDefinite.near_pos (hq : q.PositiveDefinite) :
    ∀ᶠ p : Cometric E in 𝓝 q, ∀ u : E →L[ℝ] ℝ, u ≠ 0 → 0 < u (p u) := by
  have he : ∀ᶠ p : Cometric E in 𝓝 q, ‖q - p‖ * ‖q.metric‖ < 1 :=
    (continuousAt_const.sub continuousAt_id).norm.mul continuousAt_const
    |>.eventually (gt_mem_nhds (by simp))
  filter_upwards [he] with p hp u hu
  suffices u ((q - p) u) < u (q u) by
    rwa [sub_apply, map_sub, sub_lt_self_iff] at this
  calc
    _ ≤ ‖q - p‖ * ‖u‖ ^ 2 := self_le ..
    _ ≤ ‖q - p‖ * (‖q.metric‖ * u (q u)) :=
      mul_le_mul_of_nonneg_left (hq.norm_sq_le u) (norm_nonneg _)
    _ < u (q u) := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (hq.pos hu) hp

variable {g : Gram E}

lemma _root_.OAI.Yamabe.Manifolds.IsGram.pos_inverse (hg : IsGram g) :
    PositiveDefinite g.inverse where
  symm u v := by
    obtain ⟨x, rfl⟩ := hg.isInvertible.surjective u
    obtain ⟨y, rfl⟩ := hg.isInvertible.surjective v
    rw [hg.inverse_apply, hg.inverse_apply]
    exact hg.symm x y
  pos {u} hu := by
    obtain ⟨x, rfl⟩ := hg.isInvertible.surjective u
    rw [hg.inverse_apply]
    exact hg.pos (fun h => hu (by rw [h, map_zero]))

lemma _root_.OAI.Yamabe.Manifolds.IsGram.metric_inverse (hg : IsGram g) : metric g.inverse = g :=
  hg.isInvertible.inverse_inverse

lemma _root_.OAI.Yamabe.Manifolds.IsGramIso.push_inverse [FiniteDimensional ℝ F]
    {h : Gram F} {L : E →L[ℝ] F} (hi : IsGramIso g h L) (hg : IsGram g) :
    push L g.inverse = h.inverse :=
  ext fun _ => (hi.sharp_natural hg (fun _ => rfl)).symm

end

/-! ## Smooth pointwise operations -/

variable {n : WithTop ℕ∞}

lemma contDiff_push : ContDiff ℝ n (fun p : (E →L[ℝ] F) × Cometric E => p.2.push p.1) :=
  contDiff_fst.clm_comp (contDiff_snd.clm_comp
    ((compL ℝ E F ℝ).flip.contDiff.comp contDiff_fst))

lemma contDiff_rankOne : ContDiff ℝ n (rankOne (E := E)) := by
  have h : rankOne (E := E) = (fun v => (rankOne (1 : ℝ)).push (toSpanSingletonLIE ℝ E v)) := by
    funext v
    rw [push_rankOne, toSpanSingletonLIE_apply, toSpanSingleton_apply, one_smul]
  rw [h]
  exact contDiff_push.comp ((toSpanSingletonLIE ℝ E).contDiff.prodMk contDiff_const)

lemma contDiffAt_pull [CompleteSpace E] {L : E →L[ℝ] F}
    (hL : L.IsInvertible) (q : Cometric F) :
    ContDiffAt ℝ n (fun p => pull p.1 p.2) (L, q) :=
  contDiff_push.contDiffAt.comp (L, q)
    ((hL.contDiffAt_map_inverse.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma PositiveDefinite.contDiffAt_metric [FiniteDimensional ℝ E] (hq : q.PositiveDefinite) :
    ContDiffAt ℝ n Cometric.metric q :=
  hq.isInvertible.contDiffAt_map_inverse

end Cometric

/-! ## Operations on recipes -/

namespace CometricFamily

@[simp] lemma push_zero (L : E →L[ℝ] F) :
    push L 0 = 0 :=
  funext fun _ => funext fun _ => Cometric.push_zero L

lemma push_add (q r : CometricFamily E) (L : E →L[ℝ] F) :
    push L (q + r) = q.push L + r.push L :=
  funext fun _ => funext fun _ => Cometric.push_add _ _ L

lemma push_sub (q r : CometricFamily E) (L : E →L[ℝ] F) :
    push L (q - r) = q.push L - r.push L :=
  funext fun _ => funext fun _ => Cometric.push_sub _ _ L

lemma push_smul (q : CometricFamily E) (L : E →L[ℝ] F) (a : ℝ) :
    push L (a • q) = a • q.push L :=
  funext fun _ => funext fun _ => Cometric.push_smul _ L a

@[simp] lemma push_id (q : CometricFamily E) :
    q.push (.id ℝ E) = q :=
  funext fun _ => funext fun _ => Cometric.push_id _

lemma push_push (q : CometricFamily E) (L : E →L[ℝ] F) (M : F →L[ℝ] G) :
    (q.push L).push M = q.push (M ∘L L) :=
  funext fun _ => funext fun _ => Cometric.push_push _ L M

@[simp] lemma pull_zero (L : E →L[ℝ] F) :
    pull L 0 = 0 :=
  funext fun _ => funext fun _ => Cometric.pull_zero L

lemma pull_add (q r : CometricFamily F) (L : E →L[ℝ] F) :
    pull L (q + r) = q.pull L + r.pull L :=
  funext fun _ => funext fun _ => Cometric.pull_add _ _ L

lemma pull_smul (q : CometricFamily F) (L : E →L[ℝ] F) (a : ℝ) :
    pull L (a • q) = a • q.pull L :=
  funext fun _ => funext fun _ => Cometric.pull_smul _ L a

@[simp] lemma pull_id (q : CometricFamily E) :
    q.pull (.id ℝ E) = q :=
  funext fun _ => funext fun _ => Cometric.pull_id _

lemma pull_pull (q : CometricFamily G) {L : E →L[ℝ] F} {M : F →L[ℝ] G} (hM : M.IsInvertible) :
    (q.pull M).pull L = q.pull (M ∘L L) :=
  funext fun _ => funext fun _ => Cometric.pull_pull _ hM

lemma push_pull (q : CometricFamily F) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.pull L).push L = q :=
  funext fun _ => funext fun _ => Cometric.push_pull _ hL

lemma pull_push (q : CometricFamily E) {L : E →L[ℝ] F} (hL : L.IsInvertible) :
    (q.push L).pull L = q :=
  funext fun _ => funext fun _ => Cometric.pull_push _ hL

lemma push_cross (q : CometricFamily E) (r : CometricFamily F) (L : E →L[ℝ] G) (M : F →L[ℝ] H) :
    (q.cross r).push (L.prodMap M) = (q.push L).cross (r.push M) :=
  funext fun _ => funext fun _ => Cometric.push_cross _ _ L M

lemma pull_cross (q : CometricFamily G) (r : CometricFamily H) {L : E →L[ℝ] G} {M : F →L[ℝ] H}
    (hL : L.IsInvertible) (hM : M.IsInvertible) :
    (q.cross r).pull (L.prodMap M) = (q.pull L).cross (r.pull M) :=
  funext fun _ => funext fun _ => Cometric.pull_cross _ _ hL hM

lemma cross_def (s : CometricFamily E) (r : CometricFamily F) :
    s.cross r = s.push (.inl ℝ E F) + r.push (.inr ℝ E F) := rfl

lemma metric_push (s : CometricFamily E) {L : E →L[ℝ] F} (hL : L.IsInvertible) (N : ℕ) :
    (s.push L).metric N = (s.metric N).pull L.inverse :=
  Cometric.metric_push _ hL

lemma metric_pull (s : CometricFamily F) {L : E →L[ℝ] F} (hL : L.IsInvertible) (N : ℕ) :
    (s.pull L).metric N = (s.metric N).pull L :=
  Cometric.metric_pull _ hL

lemma metric_cross {s : CometricFamily E} {r : CometricFamily F} {N : ℕ}
    (hs : (s N 1).IsInvertible) (hr : (r N 1).IsInvertible) :
    (s.cross r).metric N = (s.metric N).cross (r.metric N) :=
  Cometric.metric_cross hs hr

lemma push_backgroundTerm (q : Cometric E) (d : ℝ) (L : E →L[ℝ] F) :
    (backgroundTerm q d).push L = backgroundTerm (q.push L) d :=
  funext fun _ => funext fun _ => q.push_smul L _

lemma push_exponentialTerm (v : E) (a b : ℝ) (L : E →L[ℝ] F) :
    (exponentialTerm v a b).push L = exponentialTerm (L v) a b := by
  funext N t
  simp [push, exponentialTerm, Cometric.push_smul, Cometric.push_rankOne]

lemma push_rescale (s : CometricFamily E) (a : ℝ) (L : E →L[ℝ] F) :
    (s.rescale a).push L = (s.push L).rescale a := rfl

lemma rescale_add (s r : CometricFamily E) (a : ℝ) :
    rescale a (s + r) = s.rescale a + r.rescale a := rfl

@[simp] lemma one_rescale (s : CometricFamily E) : s.rescale 1 = s := by funext N t; simp [rescale]

lemma rescale_backgroundTerm (q : Cometric E) (d c : ℝ) :
    (backgroundTerm q d).rescale c = backgroundTerm (c • q) d := by
  funext N t
  simp only [rescale, backgroundTerm, smul_smul, div_eq_mul_inv]
  rw [mul_right_comm]

lemma rescale_exponentialTerm (v : E) (a b c : ℝ) :
    (exponentialTerm v a b).rescale c = exponentialTerm v a (c * b) := by
  funext N t
  simp [rescale, exponentialTerm, mul_assoc]

end CometricFamily

namespace InitiallyPositive

variable {s r : CometricFamily E}

lemma pos_zero (hs : InitiallyPositive s) : (s 0 1).PositiveDefinite := hs

lemma add_nonneg (hs : InitiallyPositive s) (hr : (r 0 1).PositiveSemidefinite) :
    InitiallyPositive (s + r) :=
  hs.pos_zero.add_nonneg hr

lemma nonneg_add (hs : (s 0 1).PositiveSemidefinite) (hr : InitiallyPositive r) :
    InitiallyPositive (s + r) :=
  hr.pos_zero.nonneg_add hs

lemma add (hs : InitiallyPositive s) (hr : InitiallyPositive r) : InitiallyPositive (s + r) :=
    hs.pos_zero.add hr.pos_zero

lemma push (hs : InitiallyPositive s) {L : E →L[ℝ] F} (hL : L.IsInvertible) : InitiallyPositive
    (s.push L) :=
  hs.pos_zero.push hL

lemma pull (hs : InitiallyPositive s) {L : F →L[ℝ] E} (hL : L.IsInvertible) : InitiallyPositive
    (s.pull L) :=
  hs.pos_zero.pull hL

lemma pull_iff {L : F →L[ℝ] E} (hL : L.IsInvertible) : InitiallyPositive
    (s.pull L) ↔ InitiallyPositive s :=
  Cometric.PositiveDefinite.pull_iff hL

lemma cross {r : CometricFamily F} (hs : InitiallyPositive s) (hr : InitiallyPositive r) :
    InitiallyPositive (s.cross r) :=
  hs.pos_zero.cross hr.pos_zero

lemma freeze (hs : InitiallyPositive s) : InitiallyPositive s.freeze := hs

end InitiallyPositive

end Yamabe.MetricCollapse

end

end OAI
