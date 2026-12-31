module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# A good day for score transport

As in `Judges`, offsets in the allowed cube keep us in
compact sets after enlarging the level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
open scoped Ac

variable [GenericKit.{0}]
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {f : Fleet R p}

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

open Filter _root_.Topology MGL FieldSetup

lemma ready_day (ok : S.OkLie) (fb : f.Feedback) (cl : f.Clarity l)
    {U : UFrame I} {r : Station I l y} {A} (hr : r.Valid U A)
    (n : ℕ) {q : ℝ} (q0 : 0 ≤ q) (hq : q < 1) (b : A) :
    ∀ᶠ i in U.f, ∀ x : f.Single, Ready x.D r A n q i b := by
  obtain ⟨H, hc, hn⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  have act : Continuous fun z : Offset S.n F × AutoSpace S.n F =>
      (Offset.adel z.1)⁻¹ • z.2 := by fun_prop
  obtain ⟨k, inside⟩ := S.levels.exists_superset_of_isCompact
    ((hc.prod (S.levels.isCompact n)).image act)
  have hm := hr.flight.big b b.2
  have lim : Tendsto (fun i => r.micro i b) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr hm
  obtain ⟨B, color⟩ := (hr.s.color b b.2).norm.isBoundedUnder_le
  obtain ⟨d, bound⟩ := (hr.s.score b b.2).abs.isBoundedUnder_le
  have near := (tendsto_nhds_of_tendsto_nhdsWithin (hm.side_small (r.x b))).eventually
    ((ok.chartAt_ok (r.x b).style).toLocal.near_cube (eventually_mem_set.mpr hn))
  filter_upwards [hm.lg.eventually (eventually_ge_atTop 2), lim.eventually (fb S.chassis (r.x b)),
    lim.eventually (paid d q0 hq), bound, color, near, hr.keeps_strict,
    lim.eventually (cl (r.x b) (max n k) B)]
    with i big air pay score color' near' strict clear x
  refine ⟨big, air x.has, ⟨d, pay, score⟩, ?_⟩
  intro z hz
  let hb : b.val.slot ∈ A.slots := Finset.mem_image_of_mem _ b.2
  have label : (z.site (r.s i) b hb).label ∈ S.levels (max n k) :=
    S.levels.subset (le_max_right n k) (inside
      ⟨(z.offset b, (z.pair ⟨_, hb⟩).label),
        ⟨near' _ (hz.inside b b.2), (hz.tier _).label⟩, rfl⟩)
  exact (clear x.has (z.site (r.s i) b hb)
    ((hz.tier.mono (le_max_left _ _) ⟨_, hb⟩).bound _)
    label (subset_closure (strict b b.2)) color' none).2

lemma good_day (ok : S.OkLie) (fb : f.Feedback) (cl : f.Clarity l)
    {U : UFrame I} {r : Station I l y} {A} (hr : r.Valid U A)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∃ q : ℝ, 0 ≤ q ∧ 1 - ε ≤ q ^ Fintype.card A ∧
      ∀ (x : f.Single) b, Ready x.D r A n q i b := by
  have lim : Tendsto (fun q : ℝ => q ^ Fintype.card A) (𝓝[<] 1) (𝓝 1) := by
    have h : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.pow (Fintype.card A)
  have lo : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 ≤ q :=
    eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds zero_lt_one)
  have hi : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  obtain ⟨q, le, lt, pow⟩ := (lo.and (hi.and
      (lim.eventually (le_mem_nhds (show 1 - ε < 1 by linarith))))).exists
  filter_upwards [eventually_all.mpr (ready_day ok fb cl hr n le lt)] with i hi
  exact ⟨q, le, pow, fun x b => hi b x⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
