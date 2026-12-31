module

public import OAI.NumberTheory.Langlands.Tensor.ReductionAPI
public import OAI.NumberTheory.Langlands.Tensor.GapBlowupAPI.Blowup
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.Ultralimit
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Reduction

Nonarchimedean reduction as in Paper I. We'll use the same ultralimit
lemma as for passage up the field tower. At small radii in a space
with radial dilations, convexity gives an actual limit, not just an
ultralimit; we start with a more general blowup principle.
-/

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

variable {R K L ι X : Type} [CommRing R] [Field K] [Field L]
  {τ : Tariff K} {f : R →+* K} {g : R →+* L}

namespace Tariff

open IsLocalRing in
private theorem exists_residue (h : τ.side = 0) :
    ∃ (R L : Type) (_ : CommRing R) (_ : Field L) (f : R →+* K) (g : R →+* L),
      τ.Residue f g := by
  let v : Valuation K NNReal :=
    { toFun := fun x => ⟨τ.abv x, τ.abv.nonneg x⟩
      map_zero' := NNReal.eq (map_zero _)
      map_one' := NNReal.eq (map_one _)
      map_mul' := fun x y => NNReal.eq (map_mul _ x y)
      map_add_le_max' := fun x y => NNReal.coe_le_coe.mp (by
        erw [NNReal.coe_max]
        change τ.abv (x+y) ≤ max (τ.abv x) (τ.abv y)
        simpa only [abs_eq_abv] using τ.isNonarchimedean h x y) }
  let S := v.valuationSubring
  refine ⟨S, ResidueField S, inferInstance, inferInstance,
    S.toSubring.subtype, residue S, residue_surjective, ?_, ?_⟩
  · intro a
    rw [abs_eq_abv]
    exact NNReal.coe_le_coe.mpr (show v a ≤ 1 from a.property)
  · intro a
    rw [residue_eq_zero_iff, abs_eq_abv]
    exact Valuation.mem_maximalIdeal_iff K v

private theorem tendsto_neg {u : Filter ι} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (ht : Tendsto c u atTop) {a : WithBot ℝ} (ha : a < 0) :
    Tendsto (fun i => (↑(c i) : WithBot ℝ) * a) u (𝓝 ⊥) := by
  cases a
  · exact tendsto_const_nhds.congr fun i => (coe_mul_bot (hc i).ne').symm
  · rename_i a
    have ha' : a < 0 := WithBot.coe_lt_coe.mp ha
    refine tendsto_order.mpr ⟨fun b hb => (not_lt_bot hb).elim, ?_⟩
    intro b hb
    cases b
    · exact (not_lt_bot hb).elim
    rename_i b
    filter_upwards [ht.eventually (eventually_gt_atTop (b/a))] with i hi
    rw [← WithBot.coe_mul, WithBot.coe_lt_coe]
    exact (div_lt_iff_of_neg ha').mp hi

private def Via (f : R →+* K) (g : R →+* L) (a : L) (x : ι → K) : Prop :=
  ∃ r, a = g r ∧ x = fun _ => f r

private theorem approx (hτ : τ.side = 0) (hr : τ.Residue f g)
    {u : Filter ι} {c : ι → ℝ} (hc : ∀ i, 0 < c i) (ht : Tendsto c u atTop) :
    Approx .trivial (fun i => τ.times (c i) (hc i)) u (Via f g) := by
  refine ApproxScalars.nonarch ?_ rfl (fun i => by rw [times_side, hτ, mul_zero])
  constructor
  · intro a
    obtain ⟨r,rfl⟩ := hr.surj a
    exact ⟨_,r,rfl,rfl⟩
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · rintro _ _ _ _ ⟨r,rfl,rfl⟩ ⟨s,rfl,rfl⟩
    exact ⟨r-s, by simp, by simp⟩
  · rintro _ _ _ _ ⟨r,rfl,rfl⟩ ⟨s,rfl,rfl⟩
    exact ⟨r*s, by simp, by simp⟩
  · rintro _ _ ⟨r,rfl,rfl⟩
    simp only [times_charge]
    by_cases he : g r = 0
    · rw [he, charge_zero]
      apply tendsto_neg hc ht
      rw [← τ.strictMono_size.lt_iff_lt, size_charge, size_zero]
      exact (hr.zero_iff r).mp he
    · have : τ.charge (f r) = 0 :=
        τ.strictMono_size.injective (by
          rw [size_charge, size_zero]
          exact (hr.abs_le r).eq_or_lt.resolve_right ((hr.zero_iff r).not.mp he))
      simp only [this, mul_zero, charge_trivial he]
      exact tendsto_const_nhds
  · simp only [times_side, hτ, mul_zero]
    exact tendsto_const_nhds

end Tariff

namespace Price

/-- Blowup over any specified residue field. -/
private theorem blowup {u : Ultrafilter ι} {p : ι → Price X K}
    (hp : ∀ i, (p i).Law τ) (hτ : τ.side = 0) (hr : τ.Residue f g)
    {c : ι → ℝ} (hc : Tendsto c u atTop) {d : X → X → ℝ}
    (hd : ∀ x y, Tendsto (fun i => c i * (p i).gap τ x y) u (𝓝 (d x y))) :
    ∃ q : Price X L, q.Law .trivial ∧ (∀ x y, q.gap .trivial x y = d x y) ∧
      ∀ {α} [Finite α] (A : Format X α) (t : α → R),
        Tendsto (fun i => (↑(c i) : WithBot ℝ) * (p i).eval A (f ∘ t)) u
          (𝓝 (q.eval A (g ∘ t))) := by
  let c' i := max (c i) 1
  have hpos i : 0 < c' i := lt_of_lt_of_le one_pos (le_max_right ..)
  have he : c =ᶠ[(u : Filter ι)] c' :=
    (hc.eventually (eventually_ge_atTop 1)).mono (fun i h => (max_eq_left h).symm)
  have ha := Tariff.approx hτ hr hpos (hc.congr' he)
  obtain ⟨q,hq,qlaw,qgap⟩ := exists_limitOf ha (fun i => (hp i).scale (hpos i)) (d := d)
    (fun x y => (hd x y).congr' (he.mono fun i h => by simp only [scale_gap, h]))
  refine ⟨q,qlaw,qgap, fun A t => ?_⟩
  exact (hq A (t := g ∘ t) (u := fun _ => f ∘ t) (fun a => ⟨t a,rfl,rfl⟩)).congr'
    (he.mono fun i h => by simp only [scale_eval, h])

end Price

public theorem proveGapBlowupAPI : GapBlowupAPI where
  gap_blowup := by
    intro K _ X ι τ p hp hτ c l _ hc d hd
    obtain ⟨R,L,_,_,f,g,hr⟩ := Tariff.exists_residue hτ
    obtain ⟨q,hq,hg,_⟩ := Price.blowup hp hτ hr
      (hc.mono_left (Ultrafilter.of_le l)) (fun x y => (hd x y).mono_left (Ultrafilter.of_le l))
    exact ⟨L, inferInstance, q, hq, hg⟩

namespace Price

variable [SMul ℝ X] [Zero X] {p : Price X K}

private theorem slope_mono [PlacementAPI] (hp : p.Law τ) (hτ : τ.side = 0)
    (hx : p.GapRadial τ)
    {α} [Finite α] (A : Format X α) (t : α → K) (ht : ∀ a, τ.abs (t a) ≤ 1) :
    MonotoneOn (fun r : ℝ => ↑(r⁻¹) * p.eval (A.map (r • ·)) t) (Set.Ioi 0) := by
  intro r hr s hs h
  change 0 < r at hr
  change 0 < s at hs
  have ha : 0 ≤ 1 - r/s := sub_nonneg.mpr ((div_le_one hs).mpr h)
  have hconv := hp.eval_convex hτ A t ((0 : ℝ) • ·) (s • ·) (r • ·)
    ha (show 0 ≤ r/s by positivity) (sub_add_cancel _ _) (fun i => by
      rw [hx.radial le_rfl hr.le, hx.radial le_rfl hs.le,
        zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos hr, abs_of_pos hs,
        ← mul_assoc, div_mul_cancel₀ _ hs.ne']) (fun i => by
      rw [hx.radial hr.le hs.le, hx.radial le_rfl hs.le,
        abs_of_nonpos (sub_nonpos.mpr h), zero_sub, abs_neg, abs_of_pos hs,
        ← mul_assoc, sub_mul, div_mul_cancel₀ _ hs.ne', one_mul, neg_sub])
  have hz : p.eval (A.map ((0 : ℝ) • ·)) t ≤ 0 := by
    simp only [hx.zero_smul, Format.map_const, hp.single, Tariff.vec_eq,
      soft_le_nonpos hτ.le, τ.charge_le_iff, τ.size_zero]
    exact ht
  have hbound := hconv.trans (add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos (WithBot.coe_le_coe.mpr ha) hz))
  refine (mul_le_mul_of_nonneg_left hbound
    (WithBot.coe_le_coe.mpr (inv_nonneg.mpr hr.le))).trans_eq ?_
  rw [← mul_assoc, ← WithBot.coe_mul, div_eq_mul_inv, inv_mul_cancel_left₀ hr.ne']

private theorem monotone_limit {u : Filter ℝ} [NeBot u] (hu : u ≤ 𝓝[>] 0)
    {F : ℝ → WithBot ℝ} {a} (hmono : MonotoneOn F (Set.Ioi 0)) (h : Tendsto F u (𝓝 a)) :
    Tendsto F (𝓝[>] 0) (𝓝 a) ∧ ∀ r, 0 < r → a ≤ F r := by
  have hlow (r) (hr : 0 < r) : a ≤ F r :=
    le_of_tendsto h ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr))).filter_mono hu |>.mono
      (fun _ hr' => hmono hr'.1 hr hr'.2.le))
  refine ⟨tendsto_order.mpr ⟨fun _ hb => eventually_mem_nhdsWithin.mono
    (fun r hr => hb.trans_le (hlow r hr)), ?_⟩, hlow⟩
  intro b hb
  obtain ⟨r, hr, hrb⟩ := ((eventually_mem_nhdsWithin.filter_mono hu).and
    (h.eventually (gt_mem_nhds hb))).exists
  exact (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr))).mono
      (fun _ h' => (hmono h'.1 hr h'.2.le).trans_lt hrb)

private theorem homogeneous (hx : p.GapRadial τ) (hr : τ.Residue f g)
    {q : Price X L} (h : ∀ {α} [Finite α] (A : Format X α) (t : α → R),
      Tendsto (fun r : ℝ => ↑(r⁻¹) * p.eval (A.map (r • ·)) (f ∘ t))
        (𝓝[>] 0) (𝓝 (q.eval A (g ∘ t)))) :
    q.Homogeneous := by
  intro s hs
  refine Price.ext fun A t => ?_
  choose u hu using fun a => hr.surj (t a)
  rw [along_eval, scale_eval, ← show g ∘ u = t from funext hu]
  have hmul : Tendsto (fun r => r*s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [id_eq, zero_mul] using
        ((tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ _ from nhdsWithin_le_nhds)).mul_const s))
      (eventually_mem_nhdsWithin.mono fun _ hr => mul_pos hr hs)
  refine tendsto_nhds_unique_of_eventuallyEq (h _ _)
    (tendsto_mul_price tendsto_const_nhds ((h A u).comp hmul) (.inr hs)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply, Format.map_map, Function.comp_def, hx.mul_smul hr.le hs.le]
  rw [← mul_assoc, ← WithBot.coe_mul, mul_inv_rev, mul_inv_cancel_left₀ hs.ne']

end Price

public theorem proveReductionAPI [PlacementAPI] : ReductionAPI where
  exists_reduction := by
    intro R K L X _ _ _ _ _ p τ f g hp hτ hx hr
    let u := Ultrafilter.of (𝓝[>] (0 : ℝ))
    have hu : (u : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
    have hd (x y) : Tendsto (fun r : ℝ => r⁻¹ * (p.along (r • ·)).gap τ x y)
        u (𝓝 (p.gap τ x y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin.filter_mono hu] with r hpos
      change 0 < r at hpos
      rw [Price.along_gap, hx.homog hpos.le, inv_mul_cancel_left₀ hpos.ne']
    obtain ⟨q,qlaw,qgap,hq⟩ := Price.blowup (fun r => hp.along (r • ·)) hτ hr
      (tendsto_inv_nhdsGT_zero.mono_left hu) hd
    simp only [Price.along_eval] at hq
    have hm {α} [Finite α] (A : Format X α) (t : α → R) :=
      Price.monotone_limit hu (Price.slope_mono hp hτ hx A (f ∘ t)
        (fun a => hr.abs_le (t a))) (hq A t)
    refine ⟨q,qlaw,qgap,Price.homogeneous hx hr (fun A t => (hm A t).1), ?_,
      fun A t => (hm A t).1⟩
    intro α _ A t
    simpa only [inv_one, WithBot.coe_one, one_mul,
      show ((1 : ℝ) • ·) = @id X from funext hx.one_smul, Format.map_id]
      using (hm A t).2 1 one_pos

end OAI.NumberTheory.Langlands.Tensor
