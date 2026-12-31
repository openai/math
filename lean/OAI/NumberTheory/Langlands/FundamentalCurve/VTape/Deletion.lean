module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Query
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Rank calculations: insertion and removal of individual priors. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

variable {t : VTape R G} (h : t.Valid)
open Ctx
variable {x y : Ctx R.Bundle} {ι : Type}
variable {S : Finset ι} {p : ι → t.Seat x} {w : ι → ℝ}
variable {P : ι → ι → LProfile G} {A : ι → LProfile G}

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Compatible R] in
lemma Whole.snoc_of [DecidableEq ι] {i : ι} (hi : i ∉ S)
    {u : ℝ} (hu : 0 ≤ u) (he : w i = u) (hp : t.Whole S p w) :
    t.Whole (insert i S) (t.snoc p i hu) w := by
  subst u
  exact hp.snoc hi hu

namespace Valid
include h

lemma rank_nonneg : 0 ≤ t.rank S w P := by
  by_cases hw : ∀ i ∈ S, 0 ≤ w i
  · obtain ⟨_, _, hp⟩ := t.exists_whole hw
    rw [hp.rank_eq]
    exact div_nonneg (rk_nonneg _) (pow_nonneg h.mult_pos.le _)
  · rw [rank_zero hw]

lemma rank_empty : t.rank ∅ w P = 1 := by
  rw [(Whole.empty (t := t) (fun _ => .blank)).rank_eq, h.sec_top (by simp)]
  simp only [Finset.card_empty, pow_zero, div_one, Sb.rk_top]
  exact R.rank_unit

lemma rank_antitone {Q : ι → ι → LProfile G} (hle : ∀ i ∈ S, ∀ j ∈ S, Q i j ≤ P i j) :
    t.rank S w P ≤ t.rank S w Q := by
  by_cases hw : ∀ i ∈ S, 0 ≤ w i
  · obtain ⟨_, p, hp⟩ := t.exists_whole hw
    rw [hp.rank_eq, hp.rank_eq]
    exact div_le_div_of_nonneg_right (rk_mono (h.sec_antitone hle)) (pow_nonneg h.mult_pos.le _)
  · rw [rank_zero hw, rank_zero hw]

omit h in
lemma capacity_eq_zero {B : R.Bundle} (hb : B.Neutral) (X : B.Cut) {u : ℝ} (hu : u ≤ 0) :
    B.degree.capacity X u = 0 := by
  refine le_antisymm (B.degree.capacity_le_of_forall ?_) (Degree.capacity_nonneg ..)
  intro Y _ d hd
  have : (d : EReal) ≤ 0 := hd.trans (hb.nonpos Y)
  exact add_nonpos (by exact_mod_cast this) (mul_nonpos_of_nonpos_of_nonneg hu (rk_nonneg Y))

lemma rank_insert [DecidableEq ι] {i : ι} (hi : i ∉ S)
    (hp : t.Whole S p w) (hs : SymEdges (insert i S) P) :
    t.rank (insert i S) w P =
      x.space.degree.capacity (t.query S p P (P i)) (w i) / t.k.mult ^ S.card := by
  have hn := h.neutral_whole hp
  rcases le_or_gt 0 (w i) with hw | hw
  · rw [(hp.snoc hi hw).rank_eq, h.sec_snoc hn hi hw hs, Finset.card_insert_of_notMem hi,
      h.sect.rk_sections hw (h.core_query hn), pow_succ',
      mul_div_mul_left _ _ h.mult_pos.ne']
  · rw [capacity_eq_zero hn.space _ hw.le, zero_div]
    exact rank_zero fun hh => hw.not_ge (hh i (by simp))

lemma approx_kernel {u : ℝ} (hu : 0 ≤ u) (F : LProfile G) :
    ∃ f : ℝ → Profile G, (∀ T, (f T).mass = F.mass) ∧
      Tendsto (fun T => t.k.ker u (f T)) atTop (𝓝 (t.kernel u F)) := by
  let f (T : ℝ) := F.trunc T + Profile.slab 0 1 (F.mass - (F.trunc T).mass)
  have hm (T : ℝ) : (f T).mass = F.mass := by
    have : (F.trunc T).mass ≤ F.mass := LProfile.mass_mono (F.clip_le T)
    simp [f, Profile.mass_slab, max_eq_left (sub_nonneg.mpr this)]
  refine ⟨f, hm, (t.tendsto_ker h.ranks hu F).congr_dist ?_⟩
  have ht := ((continuous_rk.tendsto _).comp (t.tendsto_ker h.ranks hu F)).sub
    (tendsto_const_nhds (x := rk (t.kernel u F)))
  rw [sub_self] at ht
  simp only [Function.comp_def] at ht
  refine ht.congr fun T => ?_
  have he : t.k.ker u (f T) ≤ t.k.ker u (F.trunc T) := by
    have hle : F.trunc T ≤ f T := fun z => le_add_of_nonneg_right (Profile.nonneg _ _)
    have := h.ranks.ker_sup hu (f T) (F.trunc T)
    rwa [sup_eq_left.mpr hle, eq_comm, inf_eq_left] at this
  rw [dist_comm, dist_eq_rdist, rdist_of_le he, h.rk_kernel hu, h.ranks.rk_ker hu (f T), hm]

open scoped RankMetric in
lemma remove {B : R.Bundle} {X Y : B.Cut} (hX : t.s.Core B X) (hY : t.s.Core B Y)
    (F : LProfile G) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u - F.mass = v) :
    rk (t.k.sections t.s u B X ⊓ (tLeft _).sub (t.kernel u F) ⊓ (tRight _).sub Y) =
    rk (t.k.sections t.s v B X ⊓ (tRight _).sub Y) := by
  obtain ⟨f, hm, hf⟩ := h.approx_kernel hu F
  refine tendsto_nhds_unique
    ((continuous_rk.tendsto _).comp
      ((tendsto_const_nhds.inf_nhds (Sb.tendsto_tLeft hf)).inf_nhds tendsto_const_nhds)) ?_
  exact tendsto_const_nhds.congr fun T =>
    (div_left_inj' h.mult_pos.ne' |>.mp (h.pair.remove hv hX hY
      (show u - (f T).mass = v by rw [hm, he]))).symm

omit h in
private lemma switch {U : Finset ι} (hs : U ⊆ S) {q : ι → t.Seat y}
    (hp : t.Whole S p w) (hq : t.Whole S q w) :
    rk (t.sec S p P ⊓ t.tests U p A) = rk (t.sec S q P ⊓ t.tests U q A) := by
  obtain ⟨e, he⟩ := hp.iso hq
  rw [← rk_insert_iso _ e, Emb.insertA_inf, insert_sec, insert_tests,
    sec_congr he (fun _ _ _ _ => rfl),
    tests_congr (fun i hi => he i (hs hi)) (fun _ _ => rfl)]

private lemma remove_snoc [DecidableEq ι] {i : ι} (hi : i ∉ S)
    (hs : SymEdges (insert i S) P) (hx : x.Neutral) {U : Finset ι} (hu : i ∉ U)
    {u v : ℝ} (hw : 0 ≤ u) (hv : 0 ≤ v) (he : u - (A i).mass = v) :
    rk (t.sec (insert i S) (t.snoc p i hw) P ⊓ t.tests (insert i U) (t.snoc p i hw) A) =
    rk (t.sec (insert i S) (t.snoc p i hv) P ⊓ t.tests U (t.snoc p i hv) A) := by
  have he' : t.tests U (t.snoc p i hv) A = (tRight _).sub (t.tests U p A) := by
    rw [← Emb.insertA_inl (y := t.leaf v) (fun B => B), insert_tests]
    exact tests_congr (fun _ hj => snoc_mem hu hj hv) (fun _ _ => rfl)
  rw [h.sec_snoc hx hi hw hs, h.sec_snoc hx hi hv hs, tests_snoc hu, he', ← inf_assoc]
  exact h.remove (h.core_query hx) (h.core_tests hx) _ hw hv he

private lemma remove_many [DecidableEq ι]
    (hp : t.Whole S p w) (hs : SymEdges S P) {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    {U : Finset ι} (hu : U ⊆ S)
    (he : ∀ i ∈ S, w i - (if i ∈ U then (A i).mass else 0) = v i) :
    rk (t.sec S p P ⊓ t.tests U p A) / t.k.mult ^ S.card = t.rank S v P := by
  induction U using Finset.induction generalizing x w with
  | empty =>
    rw [tests, Finset.inf_empty, inf_top_eq]
    exact ((hp.congr fun i hi => by simpa using (he i hi).symm).rank_eq _).symm
  | insert i U hi ih =>
    obtain ⟨S, hiS, rfl⟩ : ∃ T : Finset ι, i ∉ T ∧ S = insert i T :=
      ⟨S.erase i, Finset.notMem_erase _ _, (Finset.insert_erase
        (hu (Finset.mem_insert_self _ _))).symm⟩
    obtain ⟨_, p', hp'⟩ := t.exists_whole (S := S)
      (fun j hj => hp.nonneg j (Finset.mem_insert_of_mem hj))
    have him := Finset.mem_insert_self i S
    rw [switch hu hp (hp'.snoc hiS (hp.nonneg _ him)),
      h.remove_snoc hiS hs (h.neutral_whole hp') hi _ (hv _ him)
        (by simpa using he i him)]
    let w' := Function.update w i (v i)
    have hwp : ∀ j ∈ S, w' j = w j := fun j hj =>
      Function.update_of_ne (ne_of_mem_of_not_mem hj hiS) _ _
    have hwi : w' i = v i := Function.update_self ..
    refine ih ((hp'.congr hwp).snoc_of hiS _ hwi)
      ((Finset.subset_insert ..).trans hu) ?_
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · simp [hwi, hi]
    · simpa [hwp j hj', ne_of_mem_of_not_mem hj' hiS] using he j hj

lemma rk_with_tests [DecidableEq ι]
    (hp : t.Whole S p w) (hs : SymEdges S P)
    {U : Finset ι} (hu : U ⊆ S)
    {v : ι → ℝ} (he : ∀ i ∈ S, w i - (if i ∈ U then (A i).mass else 0) = v i) :
    rk (t.sec S p P ⊓ t.tests U p A) / t.k.mult ^ S.card = t.rank S v P := by
  by_cases hv : ∀ i ∈ S, 0 ≤ v i
  · exact h.remove_many hp hs hv hu he
  rw [rank_zero hv]
  push Not at hv
  obtain ⟨i, hi, hneg⟩ := hv
  obtain ⟨hw, e, eq⟩ := hp.at_eq i hi
  rw [← he i hi] at hneg
  split at hneg
  next hi' =>
    have hbot : t.tests U p A = ⊥ := by
      apply bot_unique
      apply (tests_le hi').trans
      rw [eq, test, t.kernel_bot h.ranks hw _ (sub_neg.mp hneg).le, Emb.insertA_bot]
    rw [hbot, inf_bot_eq, rk_bot, zero_div]
  next => exact False.elim (hw.not_gt (by simpa using hneg))

lemma rk_query (hp : t.Whole S p w) (hs : SymEdges S P)
    {v : ι → ℝ} (he : ∀ i ∈ S, w i - (A i).mass = v i) :
    rk (t.query S p P A) / t.k.mult ^ S.card = t.rank S v P := by
  classical
  exact h.rk_with_tests hp hs le_rfl (fun i hi => by rw [ite_eq_left hi, he i hi])

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
