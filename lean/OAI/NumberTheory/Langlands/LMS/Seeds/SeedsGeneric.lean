module

public import OAI.NumberTheory.Langlands.LMS.Seeds
public import OAI.NumberTheory.Langlands.LMS.PureSync
public import OAI.NumberTheory.Langlands.MixedMaxAPI
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Generic witness for seeds satisfying the budget
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.Seeds

open Langlands

open MeasureTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {M T : I → LMS C}
  {q : Seeds M} {R : ∀ i, (M i).Solar (T i)} {p : ∀ i A, M i A}

private def seed (q : Seeds M) (i) {A} (z : M i A) : Prop :=
  ∃ x c, q.cap x c ∧ z = x i

section

variable [Fintype I] [JTheory.{0}] [∀ i, (M i).Cone] (h : q.Budget R p)
include h

private lemma center {A} {x : ∀ i, M i A} {c : ℝ} (hx : q.cap x c) (i : I) :
    (M i).Centered (shift (x i) (-rk (x i))) := by
  obtain ⟨_, _, _, _, _, d, _, _, b⟩ := h i
  exact Disintegration.Calibrated.center (d := d) (h.forced b hx)

variable [HaveSync.{0}] [RelTheory.{0}]
  [HaveAggregation.{0,0}] [TitsTheory.{0}] [HaveTitsDisintegration.{0,0}]

theorem Budget.generic [Nonempty I] : Nonempty q.Generic := by
  let i : I := Classical.ofNonempty
  let U := (M i).span (seed q i)
  have : U.system.Cone := U.cone <| by
    intro _ _ hx r hr
    refine span_has_dilate hr ?_ hx
    rintro B _ ⟨x, _, hx, rfl⟩
    rcases hr.eq_or_lt with hr|hr
    · rw [← hr, zero_dilate]
      exact U.zero _
    obtain ⟨_, hs⟩ := q.scale hx r hr
    exact span_has ⟨_, _, hs, rfl⟩
  have : U.system.Pure := by
    obtain ⟨_, _, _, _, _, d, _, _, b⟩ := h i
    refine Disintegration.Series.span_pure (d := d) ⟨fun m => ⟨_, _, q.test m, rfl⟩, ?_, ?_⟩
    · rintro _ _ _ _ ⟨_, _, hx, rfl⟩ ⟨_, _, hy, rfl⟩
      exact ⟨_, _, q.mul hx hy, rfl⟩
    · rintro _ _ ⟨_, _, hx, rfl⟩
      exact h.forced b hx
  have em (j : I) : ∃ e : U.system.Embedding (M j),
      ∀ {A} (z : U.system A) {x c}, q.cap x c → U.incl z = x i → e z = x j := by
    have hs : Synchronized U.system (M j)
        (fun z y => ∃ x c, q.cap x c ∧ U.incl z = x i ∧ y = x j) := by
      constructor
      · exact fun m => ⟨_, _, q.test m, U.incl.toSolar.map_test m, rfl⟩
      · rintro _ _ _ _ _ _ ⟨_, _, hx, he, rfl⟩ ⟨_, _, hy, hf, rfl⟩
        exact ⟨_, _, q.mul hx hy, by rw [U.incl.map_mul, he, hf], rfl⟩
      · exact fun _ => U.system.centered_shift _
      · rintro _ _ _ ⟨_, _, hx, _, rfl⟩
        exact center h hx j
      · rintro _ _ _ ⟨_, _, hx, he, rfl⟩ m
        have hm : U.incl _ = _ := U.incl.toSolar.map_test m
        rw [← (U.incl.isometry _).pairing (U.incl.map_zero _), he, hm]
        exact h.global hx m i j
    obtain ⟨F, hf, hf'⟩ := HaveSync.extend hs
    have hg : U.system.Generates fun z => ∃ y, F.has z y := by
      intro V hv
      refine span_generates _ V ?_
      rintro _ _ ⟨_, _, hx, he⟩
      exact hv ⟨_, hf' ⟨_, _, hx, he, rfl⟩⟩
    obtain ⟨e, he⟩ := (RelTheory.embedding _ hf hg).exists
    exact ⟨e, fun _ _ _ hx hi => he (hf' ⟨_, _, hx, hi, rfl⟩)⟩
  choose e he using em
  refine ⟨U.system, inferInstance, inferInstance, e, ?_, ?_⟩
  · intro _ _ _ hx
    exact ⟨⟨_, span_has ⟨_, _, hx, rfl⟩⟩, fun j => he j _ hx rfl⟩
  · intro V hv
    refine span_generates _ V ?_
    rintro _ _ ⟨_, c, hx, hi⟩
    apply hv
    exact ⟨c, (funext fun j => he j _ hx hi).symm ▸ hx⟩

end

namespace Generic

variable (g : q.Generic)

@[expose] def quotes : g.G.Quotes where
  cap x := q.cap (fun i => g.e i x)
  split hm := by
    obtain ⟨m, rfl⟩ := hm.exists_test
    have hm' : (fun i => g.e i (m.eval g.G)) = _ :=
      funext fun i => (g.e i).toSolar.map_test m
    rw [hm']
    exact q.test m
  mul hx hy := by
    simp_rw [Embedding.map_mul]
    exact q.mul hx hy

lemma generates : g.quotes.Generates := by
  intro V hv
  have := g.cone
  exact g.gen V fun _ x ⟨_, hx⟩ => hv ⟨x, _, _, hx, one_pos, one_dilate x⟩

@[expose] def solar (R : ∀ i, (M i).Solar (T i)) (i) : g.G.Solar (T i) where
  toFun x := R i (g.e i x)
  dist_le x y := ((R i).dist_le ..).trans ((g.e i).dist_map x y).le
  dist_zero x := ((R i).dist_zero ..).trans ((g.e i).dist_zero x)
  map_shift _ _ := by rw [(g.e i).map_shift, (R i).map_shift]
  map_act _ _ := by rw [(g.e i).map_act, (R i).map_act]
  map_sum _ _ _ := by rw [(g.e i).map_sum, (R i).map_sum]
  map_mul _ _ := by rw [(g.e i).map_mul, (R i).map_mul]

variable [Fintype I] [Nonempty I] [∀ i, (M i).Cone]

lemma budget (h : q.Budget R p) (P : g.G.Section)
    (hp : ∀ i A, g.e i (P A) = p i A) :
    g.quotes.Budget (fun _ => 1) (g.solar R) P Finset.univ where
  cases := .inr ⟨Finset.univ_nonempty, Finset.mem_univ⟩
  bound {A x y c} hx hy s hs := by
    have := g.cone
    rw [Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i)]
    obtain ⟨m, rfl⟩ := hy.exists_test
    let i : I := Classical.ofNonempty
    have hm (j) : g.e j (m.eval g.G) = _ := (g.e j).toSolar.map_test m
    have hb := h.bound i hx m
    have hi := (g.e i).isometry A
    have hz := (g.e i).map_zero A
    simp_rw [← hm] at hb
    rw [← hp, hi.pairing hz, ← hi.dilate hz, ← hi.coneAdd hz, hi.pairing hz] at hb
    have hj (j) (z) : (g.solar R j).J x z = (R j).J (g.e j x) z := by
      unfold Solar.J
      simp only [← ((g.e j).isometry A).dilate ((g.e j).map_zero A), (g.e j).dist_zero]
      rfl
    simp only [hj, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rwa [sub_add_eq_add_sub, sub_le_iff_le_add]

end Generic
end OAI.NumberTheory.Langlands.LMS.Seeds
