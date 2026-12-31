module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Straight bars

The reduction of a generic cut gives pictures up through any
width, with linear length profile. Here `W` is raw window width;
`h` is height in picture units. For order preservation it suffices
that generic containment hold up to a negligible difference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sound

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

universe u v
variable {I : Type u} {U : UFrame I} (S : Sound U)
    {C : I → Ac.{v}} [GenericSeed.{v}]
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {V : ∀ i, FB (C i)}

variable (W : I → ℝ) (Y : ∀ i, Sb (gen _ (V i)))

def Rate (r : ℝ) : Prop :=
  Tendsto (fun i => rk (Y i) / S.unit i) U.f (𝓝 r)

def tubeRaw (h : ℝ) (i) : Sb (win (W i) (V i)) :=
  genTail (W i) (S.width i * h) (Y i)

variable [Serre.Available.{max u v}]

def tube (h : ℝ) := S.capture (S.tubeRaw W Y h)

variable {S Y} {r : ℝ}

namespace Rate

omit [Serre.Available] in
lemma nonneg (hr : S.Rate Y r) : 0 ≤ r :=
  ge_of_tendsto hr (.of_forall fun i => div_nonneg ((len _).sb_nonneg _) (S.unit_pos i).le)

variable {W}

lemma shows (hr : S.Rate Y r) (W) (h : ℝ) :
    S.Shows (S.tubeRaw W Y h) (S.tube W Y h) := by
  apply S.shows_capture
  use max h 0 * (r+1)
  unfold Rate at hr
  filter_upwards [hr.eventually (ge_mem_nhds (lt_add_one r))] with i hi
  rw [tubeRaw, rk_genTail]
  calc
    _ ≤ (S.width i * max h 0) * ((r+1) * S.unit i) := by
      apply mul_le_mul
      · rw [mul_max_of_nonneg _ _ (S.width_pos i).le, mul_zero]
        exact max_le_max (min_le_left ..) le_rfl
      · exact (div_le_iff₀ (S.unit_pos i)).mp hi
      · exact (len _).sb_nonneg _
      · exact mul_nonneg (S.width_pos i).le (le_max_right ..)
    _ = _ := by unfold scale; ring

variable {h t : ℝ}

lemma length (hr : S.Rate Y r) (hw : ∀ᶠ i in U.f, S.width i * h ≤ W i) :
    rk (S.tube W Y h) = max h 0 * r := by
  apply tendsto_nhds_unique (hr.shows W h).tendsto
  unfold Rate at hr
  refine (hr.const_mul _).congr' ?_
  filter_upwards [hw] with i hi
  rw [tubeRaw, rk_genTail_of_le hi, ← mul_zero (S.width i),
    ← mul_max_of_nonneg _ _ (S.width_pos i).le, mul_zero, scale]
  rw [mul_assoc, mul_div_mul_left _ _ (S.width_pos i).ne', mul_div_assoc]

lemma tube_nonpos (hr : S.Rate Y r) (W) (hh : h ≤ 0) :
    S.tube W Y h = ⊥ :=
  (hr.shows W h).eq S.shows_bot (.of_forall fun i =>
    genTail_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (S.width_pos i).le hh) _)

lemma lower_tube (hr : S.Rate Y r) (hw : ∀ᶠ i in U.f, S.width i * h ≤ W i) (ht : 0 ≤ t) :
    lower t (S.tube W Y h) = S.tube W Y (h-t) := by
  refine ((hr.shows W h).lower _).eq (hr.shows W _) ?_
  filter_upwards [hw] with i hi
  rw [tubeRaw, lower_genTail hi (mul_nonneg (S.width_pos i).le ht), tubeRaw, mul_sub]

lemma height (hr : S.Rate Y r) (hw : ∀ᶠ i in U.f, S.width i * h ≤ W i) (ht : t ≤ h) :
    S.tube W Y t ≤ S.tube W Y h := by
  have e := hr.lower_tube hw (sub_nonneg.mpr ht)
  rw [sub_sub_cancel] at e
  exact e ▸ lower_le ..

lemma le_gen (hr : S.Rate Y r) (W h) :
    (S.tube W Y h).val ≤ S.sub (fun i => genRed (W i) (Y i)) := by
  rw [← (hr.shows W h).val]
  exact S.sub_mono (.of_forall fun _ => push_tau_le ..)

variable {Z : ∀ i, Sb (gen _ (V i))} {s : ℝ}

lemma mono (hr : S.Rate Y r) (hs : S.Rate Z s)
    (hw : ∀ᶠ i in U.f, S.width i * h ≤ W i)
    (e : Tendsto (fun i => gap (Y i) (Z i) / S.unit i) U.f (𝓝 0)) :
    S.tube W Y h ≤ S.tube W Z h := by
  have g : S.Rate (Y ⊔ Z) s := by
    simpa only [Rate, Pi.sup_apply, gap_eq, sub_div, sub_add_cancel, zero_add] using e.add hs
  have hz : S.tube W Z h ≤ S.tube W (Y ⊔ Z) h :=
    (hs.shows W h).mono (g.shows W h) (.of_forall fun _ => genTail_mono _ _ le_sup_right)
  have hz' : S.tube W Z h = S.tube W (Y ⊔ Z) h := by
    by_contra n
    have := rk_strictMono (hz.lt_of_ne n)
    rw [hs.length hw, g.length hw] at this
    exact (lt_irrefl _ this)
  rw [hz']
  exact (hr.shows W h).mono (g.shows W h) (.of_forall fun _ => genTail_mono _ _ le_sup_left)
