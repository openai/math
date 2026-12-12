module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowSchedule
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.MeshProof

/-!
# Window schedule lemmas
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open VolumeComparison Filter Topology OAI.NumberTheory.Transcendence.Schanuel Presentation

namespace Calendar

variable {w : Calendar} {k S R H θ : ℝ}

lemma Due.finite (h : w.Due k S R H θ) :
    ∃ s : Set ℕ+, s.Finite ∧ ∀ᶠ b in atTop, w.window b ∈ s :=
  ⟨Subtype.val ⁻¹' Set.Iic ⌊2 * H * k / (θ * S)⌋₊,
    (Set.finite_Iic _).preimage Subtype.val_injective.injOn,
    h.mono fun _ hb => Nat.le_floor hb.large⟩

lemma Due.speed (h : w.Due k S R H θ) (p : ℕ+) :
    (w.board p).Speed := by
  refine ⟨p * (2 * (θ*R/k)), ?_⟩
  filter_upwards [h] with b hb
  change tick b * (↑(p.val * (w.size b).val) : ℝ) ≤ _
  rw [Nat.cast_mul, mul_left_comm]
  gcongr 1
  rw [← le_div_iff₀' (tick_pos b)]
  exact hb.upper.trans_eq (by ring)

lemma Due.settle (h : w.Due k S R H θ)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ p : ℕ+, (∀ᶠ b in u, w.window b = p) ∧
      (w.board p).Fits k S R H θ u tick := by
  obtain ⟨s,hs,f⟩ := h.finite
  have ex : ∀ᶠ b in u, ∃ p ∈ s, w.window b = p :=
    (f.filter_mono hu).mono fun b hb => ⟨_,hb,rfl⟩
  obtain ⟨p,-,hp⟩ := (Ultrafilter.eventually_exists_mem_iff hs).mp ex
  refine ⟨p,hp,?_⟩
  filter_upwards [Filter.Eventually.filter_mono hu h, hp] with b hb he
  subst p
  exact hb.toMesh

lemma Due.patch (h : w.Due k S R H θ)
    {F : ℕ+ → ℕ → Prop} (hf : ∀ p, ∀ᶠ b in atTop, F p b) :
    ∀ᶠ b in atTop, F (w.window b) b := by
  obtain ⟨s,hs,f⟩ := h.finite
  have g : ∀ᶠ b in atTop, ∀ p ∈ s, F p b :=
    (eventually_all_finite hs).mpr (fun p _ => hf p)
  exact (g.and f).mono fun b hb => hb.1 _ hb.2

end Calendar

lemma tick_pos_tendsto : Tendsto tick atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tick_tendsto, .of_forall tick_pos⟩

lemma eventually_calendar {H θ βmax : ℝ} (hH : 0 < H) (hθ : 0 < θ) (hb : βmax < 1) :
    ∀ᶠ k in atTop, ∀ β ≤ βmax, ∀ R > 0,
      ∃ w : Calendar, w.Due k (k ^ β) R H θ := by
  filter_upwards [meshClaim H θ βmax 1 hH hθ hb] with k hk β hβ R hR
  have ex : ∀ᶠ b in atTop, ∃ p : ℕ+ × ℕ+,
      Pick k (k ^ β) R H θ (tick b) p.1 p.2 := by
    filter_upwards [tick_pos_tendsto.eventually (hk _ hβ _ hR).1] with b eb
    obtain ⟨P,m,hP,pm⟩ := eb
    obtain ⟨j,rfl⟩ := pm.round.2.1
    exact ⟨(⟨P, by exact_mod_cast hP⟩, ⟨2^j, by positivity⟩), pm⟩
  obtain ⟨p,hp⟩ := ex.choice
  exact ⟨⟨fun b => (p b).1, fun b => (p b).2⟩, hp⟩

private lemma cool {f : ℕ → ℕ} (hf : ∀ b, 0 < f b)
    (h : ∃ C : ℝ, ∀ᶠ b in atTop, tick b * (f b : ℝ) ≤ C) :
    Tendsto (fun b => tick b * Real.log (f b)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (fun b => Real.log (tick b) * tick b) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp tick_pos_tendsto
  have ht' := (tick_tendsto.mul_const C).sub ht
  rw [zero_mul, sub_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (.of_forall fun b => mul_nonneg (tick_pos _).le
      (Real.log_nonneg (by exact_mod_cast hf b))) ?_
  filter_upwards [hC] with b hb
  rw [le_sub_iff_add_le', mul_comm (Real.log _), ← mul_add,
    ← Real.log_mul (tick_pos _).ne' (Nat.cast_ne_zero.mpr (hf b).ne')]
  refine mul_le_mul_of_nonneg_left ?_ (tick_pos b).le
  exact (Real.log_le_sub_one_of_pos (mul_pos (tick_pos _) (Nat.cast_pos.mpr (hf _))))
    |>.trans ((sub_le_self _ zero_le_one).trans hb)

namespace Board

variable {w : Board ℕ} {K : Type} [Field K] (a : PrescribedBranch K)

/-- For counting the repetition-tag cost. -/
lemma Speed.log_fee (h : w.Speed) :
    Tendsto (fun b => tick b * Real.log (a.d * (w.N b : ℝ))) atTop (𝓝 0) := by
  have v := (tick_tendsto.mul_const (Real.log a.d)).add (cool (fun _ => NeZero.pos _) h)
  simp_rw [zero_mul, zero_add, ← mul_add] at v
  simpa only [Real.log_mul (by positivity : (a.d : ℝ) ≠ 0)
    (Nat.cast_ne_zero.mpr (NeZero.ne _))] using v

lemma Speed.all_crew (h : w.Speed) {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    Crew tick atTop k R 1 w.all := by
  have t := tick_tendsto.mul (cool (fun _ => NeZero.pos _) h)
  rw [zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds (by positivity : 0 < 1 * (R/k)^2))] with b hb
  change tick b ^ 2 * Real.log (Fintype.card (Fin (w.N b))) ≤ _
  rwa [Fintype.card_fin, sq (tick b), mul_assoc]

lemma array_crew {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    Crew tick atTop k R 1 a.array := by
  have t := (tick_tendsto.pow 2).mul_const (Real.log (Fintype.card (Fin a.d)))
  rw [zero_pow (by decide), zero_mul] at t
  exact t.eventually (ge_mem_nhds (by positivity : 0 < 1 * (R/k)^2))

end Board

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
