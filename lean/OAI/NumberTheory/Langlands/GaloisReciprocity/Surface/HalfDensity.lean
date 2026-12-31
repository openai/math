module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.HalfOps
public import OAI.MeasureTheory.Langlands.IterAdds
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Centering the occupation layer integral

Centering on masks implies centering on arbitrary measurable tests
of bounded density. Also quantify depth correlation on independent
port factors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

open MeasureTheory.Langlands

variable {K : Sky} {S : Static} (F : Surface K S)
  {X : Shape K} {A B C : Alphabet}

def dye (s : Side) (z : K.Z) : ℝ :=
  match s with
  | .low => 1
  | .high => Real.exp z.1.toAdd

theorem dye_pos (s : Side) (z : K.Z) : 0 < dye s z := by
  cases s
  · exact one_pos
  · exact Real.exp_pos _

theorem dye_mass (s : Side) (p : Profile K.G) :
    AddsTo K.κ (fun z => dye s z * p z) (s.mass p) := by
  cases s
  · simpa [dye, Profile.mass] using AddsTo.of_integrable p.integrable
  · rw [Side.mass_high, Profile.moment_eq_mass_weight]
    exact (AddsTo.of_integrable (p.weight 1).integrable).congr fun z => by simp [dye]

/-- Signed layer of occupancy. -/
def dyeLayer (s : Side) (x : (F.slot X).Flag A) (t : ℝ) (z : K.Z) : ℝ :=
  dye s z * (F.occ (x.ge t) z - if t ≤ 0 then X.thick z else 0)

/-- Signed layer of occupancy, after intersecting with a test cut. -/
def dyeTest (s : Side) (x : (F.slot X).Flag A) (v : (F.slot X).Cut A) (t : ℝ) (z : K.Z) : ℝ :=
  dye s z * (F.occ (x.ge t ⊓ v) z - if t ≤ 0 then F.occ v z else 0)

namespace SlotLaw

variable {F} (hf : F.SlotLaw) (x : (F.slot X).Flag A)
include hf

theorem iterTest (v : (F.slot X).Cut A) :
    IterAdds volume K.κ (F.dyeTest X.side x v) (X.mass * x.pair (.ind v)) := by
  obtain ⟨hi, he⟩ := Score.pair_ind_by_layer x.l2.l1 v
  rw [he]
  refine IterAdds.of_addsTo ((AddsTo.of_integrable hi).const_mul X.mass) ?_
  have h (w : (F.slot X).Cut A) :
      AddsTo K.κ (fun z => dye X.side z * F.occ w z) (X.mass * rk w) := by
    rw [← len, hf.len_eq]
    exact dye_mass ..
  intro t
  rw [inf_comm]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht, mul_sub]
    refine ((h _).sub (h v)).congr fun z => ?_
    rw [dyeTest, ite_eq_left ht, mul_sub]
  · rw [ite_eq_right ht, sub_zero]
    refine (h _).congr fun z => ?_
    rw [dyeTest, ite_eq_right ht, sub_zero]

theorem iterLayer :
    IterAdds volume K.κ (F.dyeLayer X.side x) (X.mass * x.mean) := by
  rw [← Score.pair_ind_top]
  refine (hf.iterTest x ⊤).congr fun t => ?_
  filter_upwards [hf.occ_top (X := X) (A := A)] with z hz
  rw [dyeTest, dyeLayer, inf_top_eq, hz]

variable {x}

theorem centeredLayer (hx : F.Centered x) (s : Side) {w : K.Z → ℝ} (mw : Measurable w)
    {c : ℝ} (hw : ∀ᵐ z ∂K.κ, ‖w z‖ ≤ c) :
    IterAdds volume K.κ (fun t z => w z * F.dyeLayer s x t z) 0 := by
  have hm (u) (hu : MeasurableSet u) :
      IterAdds volume K.κ (fun t => u.indicator (F.dyeLayer s x t)) 0 := by
    let Y : Shape K := ⟨s, X.thick.restrict hu⟩
    have m : Y.Mask X := Eventually.of_forall fun z => by
      by_cases h : z ∈ u <;> simp [Y, h]
    have h := hf.iterLayer ((F.res m).flag x)
    rw [hx m, mul_zero] at h
    refine h.congr fun t => ?_
    filter_upwards [hf.occ_crop m.starts (x.ge t),
      hf.occ_le ((F.res m).cut (x.ge t))] with z he hl
    rw [dyeLayer, Beam.ge_flag]
    by_cases hz : z ∈ u
    · have e : Y.thick z = X.thick z := by simp [Y, hz]
      rw [res, he e, e, Set.indicator_of_mem hz]
      rfl
    · have e : Y.thick z = 0 := by simp [Y, hz]
      rw [e, Set.indicator_of_notMem hz]
      rw [e] at hl
      rw [le_antisymm hl ((F.occ _).nonneg z), ite_self, sub_zero, mul_zero]
  have h : IterAdds volume K.κ (F.dyeLayer s x) 0 := by
    simpa using hm Set.univ MeasurableSet.univ
  have hs (t) : 0 ≤ᵐ[K.κ] F.dyeLayer s x t ∨ F.dyeLayer s x t ≤ᵐ[K.κ] 0 := by
    by_cases ht : t ≤ 0
    · right
      filter_upwards [hf.occ_le (x.ge t)] with z hz
      rw [dyeLayer, ite_eq_left ht]
      exact mul_nonpos_of_nonneg_of_nonpos (dye_pos s z).le (sub_nonpos.mpr hz)
    · left
      refine Eventually.of_forall fun z => ?_
      rw [dyeLayer, ite_eq_right ht, sub_zero]
      exact mul_nonneg (dye_pos s z).le ((F.occ _).nonneg z)
  refine IterAdds.weight hm mw ((h.norm_of_sign hs).const_mul c) fun t => ?_
  filter_upwards [hw] with z hz
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem frac_spec (v : (F.slot X).Cut B) :
    ∀ᵐ z ∂K.κ, F.frac v z ∈ Set.Icc 0 1 ∧ F.frac v z * X.thick z = F.occ v z := by
  filter_upwards [hf.occ_le v] with z hl
  unfold frac
  have hn := (F.occ v).nonneg_apply z
  rcases (X.thick.nonneg z).eq_or_lt with e | h
  · change (0 : ℝ) = X.thick z at e
    have he := le_antisymm (hl.trans e.symm.le) hn
    simp [← e, he]
  · exact ⟨⟨div_nonneg hn h.le, (div_le_one h).mpr hl⟩, div_mul_cancel₀ _ h.ne'⟩

theorem frac_norm (v : (F.slot X).Cut B) :
    ∀ᵐ z ∂K.κ, ‖F.frac v z‖ ≤ 1 :=
  (hf.frac_spec v).mono fun _ h => (Real.norm_of_nonneg h.1.1).trans_le h.1.2

omit hf in
theorem frac_measurable (v : (F.slot X).Cut B) : Measurable (F.frac v) :=
  (F.occ v).measurable.div X.thick.measurable

theorem dyeCorr (hh : F.HalfLaw) {f : Port A C} {g : Port B C} (ha : f.Apart g)
    (x : (F.slot X).Flag A) (v : (F.slot X).Cut B) (s t) :
    ∀ᵐ z ∂K.κ,
      F.dyeTest s ((F.slot X).run f x) ((F.slot X).push g v) t z -
        F.frac v z * F.dyeLayer s x t z ∈
      Set.Icc 0 (2 * F.dyeTest s x (F.half X) t z - F.dyeLayer s x t z) := by
  let u := x.ge t
  let w := (F.slot X).push f u ⊓ (F.slot X).push g v
  let h := u ⊓ F.half X
  filter_upwards [hh.correlation ha u v, hf.frac_spec w, hf.frac_spec h,
    hf.frac_spec u, hf.frac_spec v, hf.occ_half X (A := A), hf.occ_push g v] with
    z hc hw hh hu hv eh ev
  rw [dyeTest, dyeTest, dyeLayer, Rack.ge_run, ev, eh, ← hv.2, ← hw.2, ← hu.2, ← hh.2]
  have hn := mul_nonneg (dye_pos s z).le (X.thick.nonneg_apply z)
  change F.frac w z - F.frac u z * F.frac v z ∈
    Set.Icc 0 (2 * F.frac h z - F.frac u z) at hc
  constructor
  · have l := mul_nonneg hn hc.1
    split <;> linear_combination l
  · have r := mul_le_mul_of_nonneg_left hc.2 hn
    split <;> linear_combination r

theorem slot_corr_ind (hh : F.HalfLaw) {f : Port A C} {g : Port B C} (ha : f.Apart g)
    (hx : F.Centered x) (v : (F.slot X).Cut B) :
    ((F.slot X).run f x).pair (.ind ((F.slot X).push g v)) ∈
      Set.Icc 0 (x.pair (F.signHalf X).toScore) := by
  rcases (F.slot X).rank_spec with e | e
  · rw [(F.slot X).trivial_flag x e]
    simp
  have hp := (hf.slot_rank X).mp e
  have m := (hf.iterTest ((F.slot X).run f x) ((F.slot X).push g v)).sub
    (hf.centeredLayer hx X.side (frac_measurable v) (hf.frac_norm v))
  rw [sub_zero] at m
  constructor
  · rw [← mul_le_mul_iff_right₀ hp, mul_zero]
    exact IterAdds.zero.mono m fun t => (hf.dyeCorr hh ha x v X.side t).mono fun _ h => h.1
  · rw [pair_signHalf, ← mul_le_mul_iff_right₀ hp, mul_sub, mul_left_comm X.mass 2]
    exact m.mono (((hf.iterTest x (F.half X)).const_mul 2).sub (hf.iterLayer x)) fun t =>
      (hf.dyeCorr hh ha x v X.side t).mono fun _ h => h.2

end SlotLaw
end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
