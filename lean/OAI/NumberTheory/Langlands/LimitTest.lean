module

public import OAI.NumberTheory.Langlands.EN.Patchbay
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tests on transfers
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

open scoped Ac

variable {C : Ac.{0}} {S : Scene C} {W : S.Windows} {X : C}
variable {h c : ℝ}

theorem Step.selfStep (h : ℝ) (hc : 0 ≤ c) : Step h h c := ⟨hc, le_add_of_nonneg_right hc⟩

theorem cross_close {a b : ℝ} {x : Sb (W.dual a X)} {y : Sb (W.dual b X)} {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 c))
    (h : ∀ ε, 0 < ε → W.Cross a b (f ε) x y) :
    W.Cross a b c x y :=
  gap_eq_zero.mp (tendsto_nhds_unique (((continuous_gap_shift ..).tendsto _).comp hf)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ε hε =>
      (gap_eq_zero.mpr (h ε hε)).symm)))

def remains (h c : ℝ) := max 0 (max 0 h - c)

theorem remains_nonneg (h c) : 0 ≤ remains h c := le_max_left ..

theorem remains_mul (h c) {r : ℝ} (hr : 0 ≤ r) :
    remains h c * r = remains (h * r) (c * r) := by
  simp only [remains, max_mul_of_nonneg _ _ hr, sub_mul, zero_mul]

theorem le_drop_top_iff {x : Sb (W.dual h X)} (hc : 0 ≤ c) :
    x ≤ W.drop h h c ⊤ ↔ W.Cross h h (remains h c) x ⊥ := by
  rw [← W.read_le_read, W.read_drop (.selfStep h hc), Cross, read_bot,
    read_top, anchor, shift_shift, ← sub_eq_add_neg]
  let x0 : S.P X := 0
  suffices BT.shift x0 (max 0 h - c) ⊔ x0 = BT.shift x0 (remains h c) from by rw [this]
  unfold remains
  rcases le_total 0 (max 0 h - c) with h | h
  · rw [max_eq_right h, sup_eq_left.mpr (le_shift x0 h)]
  · rw [max_eq_left h, sup_eq_right.mpr (shift_le x0 h), shift_zero]

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open scoped Ac
open Arrows.Scene.Windows

variable {I : Type} {F : LabelFamily I} {s : ULScale I} {B : Patchbay F s}
variable [Env] [PatchTheorem] {X : B.C} {h : ℝ}

theorem Rep.cross {a b t : ℝ} {us vs u v}
    (px : B.Rep a X us u) (py : B.Rep b X vs v) (st : Step a b t)
    (hc : ∀ᶠ i in F.U.f, (B.Ss i).W.Cross _ _ (t * s.T i) (us i) (vs i)) :
    B.S.W.Cross a b t u v := by
  classical
  let P i := (B.Ss i).W.Cross _ _ (t * s.T i) (us i) (vs i)
  refine B.live.cross
    (px.congr (u' := fun i => if P i then us i else ⊥)
      (hc.mono fun _ h => (ite_eq_left (show P _ from h)).symm))
    (py.congr (u' := fun i => if P i then vs i else ⊥)
      (hc.mono fun _ h => (ite_eq_left (show P _ from h)).symm)) fun i => ?_
  split
  · assumption
  · exact Cross.bot _ (st.scale s i) _

/-- A thermal prefix can be recognized up to ε at finite level. -/
theorem Rep.threshold {us u} (px : B.Rep h X us u) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ ε, 0 < ε → ∀ᶠ i in F.U.f,
      (B.Ss i).W.drop (h * s.T i) _ ((c + ε) * s.T i) ⊤ ≤ us i ∧
      us i ≤ (B.Ss i).W.drop (h * s.T i) _ (max 0 (c - ε) * s.T i) ⊤) :
    u = B.S.W.drop h h c ⊤ := by
  apply le_antisymm
  · rw [le_drop_top_iff hc]
    have ht : Tendsto (fun ε => remains h (max 0 (c - ε))) (𝓝[>] 0) (𝓝 (remains h c)) := by
      have : Continuous (fun ε => remains h (max 0 (c - ε))) := by unfold remains; fun_prop
      simpa only [sub_zero, max_eq_right hc] using
        (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
    refine cross_close ht fun ε hε =>
      px.cross (B.rep_bot h X) (.selfStep h (remains_nonneg ..)) ((hs ε hε).mono fun i hi => ?_)
    rw [remains_mul _ _ (s.T_pos i).le]
    exact (le_drop_top_iff (mul_nonneg (le_max_left ..) (s.T_pos i).le)).mp hi.2
  · rw [B.S.W.drop_le (.selfStep h hc)]
    have ht : Tendsto (fun ε => c + ε) (𝓝[>] 0) (𝓝 c) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        have : Continuous (fun ε => c + ε) := by fun_prop
        simpa using this.tendsto 0)
    refine cross_close ht fun ε hε => ?_
    have st := Step.selfStep h (add_nonneg hc hε.le)
    exact (B.rep_top h X).cross px st ((hs ε hε).mono fun i hi =>
      ((B.Ss i).W.drop_le (st.scale s i)).mp hi.1)

variable (B) (X) (f : B.ArrayMor X X)

theorem map_lift_zero (hz : ∀ᶠ i in F.U.f, (B.mic h i).map (f i) = 0) :
    (B.mac h).map (B.lift X X f) = 0 := by
  apply (len_faithful _).rk_eq_zero.mp
  unfold Length.rk
  rw [(B.rep_range X X h f).uniq ((B.rep_bot h X).congr
    (hz.mono fun i hi => by rw [hi, Mor.range_zero])), Length.sb_bot]

theorem lift_unit
    (hl : ∀ h : ℝ, 0 < h → ∀ ε, 0 < ε → ∀ᶠ i in F.U.f,
      let T := (⊤ : Sb (B.mic h i (B.src X i)))
      (len _).sb T - (len _).sb ((B.mic h i).map (f i)).range ≤ ε * (len _).sb T) :
    IsUnit (B.lift X X f) := by
  apply (Mor.isUnit_iff _).mpr
  refine B.S.W.reflects _ (fun h => (len_faithful _).isIso_iff.mpr (and_self_iff.mpr ?_))
  rw [Length.rk, ← Length.sb_top]
  refine le_antisymm ((len _).sb_mono le_top) ?_
  let T := (⊤ : Sb (B.mac h (B.tgt X)))
  rcases le_or_gt h 0 with hh|hh
  · have : T = ⊥ := by
      apply B.S.W.read_injective h
      rw [read_top, read_bot, max_eq_left hh, Arrows.Scene.anchor_zero]
    exact (len _).sb_mono (this.le.trans bot_le)
  have ht : Tendsto (fun ε => ε * (len _).sb T) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun ε => ε * (len _).sb T) := by fun_prop
    simpa using this.tendsto 0
  refine sub_nonpos.mp (ge_of_tendsto ht ?_)
  have lm := (B.rep_top h X).lim_len
  refine eventually_mem_nhdsWithin.mono fun ε hε => le_of_tendsto_of_tendsto
    (lm.sub (B.rep_range X X h f).lim_len) (lm.const_mul ε) ?_
  filter_upwards [hl h hh ε hε] with i hi
  rw [← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi (s.L_pos i).le

end OAI.NumberTheory.Langlands.EN.Patchbay
