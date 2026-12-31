module

public import OAI.NumberTheory.Langlands.PNT.Targets.Statement
import OAI.NumberTheory.Langlands.PNT.Vague
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary
import OAI.NumberTheory.Langlands.PNT.Higher
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Prime ideal theorem, Mertens, splitting criterion and uniform net

From HeckePNT and PicardNet.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.Targets

open Langlands

open _root_.Filter Topology _root_.MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem split_iff [IsGalois ℚ F] (v : FinPlace F) :
    Split F v.p ↔ v.absRamIdx = 1 ∧ v.q = v.p.val := by
  have ne : (Module.finrank ℚ F : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  rw [Split, ← Nat.cast_inj (R := ℝ), ← inv_inj, ← v.weight_eq_inv_card,
    Place.weight, ← one_div, div_left_inj' ne, Nat.cast_eq_one]
  change absDegree v.Comp = 1 ↔ _
  have : v.q = v.p.val ↔ v.resDeg = 1 := by
    simpa only [← v.q_eq, pow_one] using
      ((pow_right_strictMono₀ v.p.property.one_lt).injective.eq_iff (a := v.resDeg) (b := 1))
  rw [v.absDegree_comp, mul_eq_one_iff_of_one_le v.absRamIdx_pos v.resDeg_pos, this]

theorem split_degreeOne [IsGalois ℚ F] : ∀ᶠ v in degreeOne F, Split F v.p := by
  filter_upwards [eventually_degreeOne, (FinPlace.almost_every_ramIdx
    (algebraMap ℚ F)).degreeOne] with v q ram
  rw [FinPlace.ramIdxOf_algebraMap, FinPlace.ramIdx_rat] at ram
  exact (split_iff v).mpr ⟨ram, q⟩

theorem restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : FinPlace F → E} {d : E} (h : HasPNT (ideals F) w d)
    {B : ℝ} (hw : ∀ v, ‖w v‖ ≤ B)
    {s} (hs : s ∈ degreeOne F) :
    HasPNT (ideals F) (fun v => if v ∈ s then w v else 0) d := by
  refine h.congr_degreeOne (D := B) ?_ (fun v _ => ?_)
  · filter_upwards [hs] with v hv using ite_eq_left hv
  · split
    · rw [sub_self, norm_zero]
      exact (norm_nonneg _).trans (hw v)
    · rw [zero_sub, norm_neg]
      exact hw _

theorem mertens [IdealTheorem] {s} (hs : s ∈ degreeOne F) : Mertens s := by
  obtain ⟨K, h⟩ := (restrict (IdealTheorem.all F) (fun _ => le_rfl) hs).mertens
  refine ⟨K, fun X hx => ?_⟩
  simpa only [smul_eq_mul, mul_ite, mul_one, mul_zero, Real.norm_eq_abs] using!
    h X (one_le_two.trans hx)

theorem prime [HeckePNT] (χ : HeckeChar F) (un : χ.IsUnitary)
    (exclude : ∀ τ : ℝ, τ ≠ 0 → χ ≠ HeckeChar.normPow F (Complex.I * τ)) :
    let b : ℂ := if χ = 1 then 1 else 0
    Vague (fun t v => Real.log v.q - t) χ.atPrime volume b ∧
    Tendsto (fun X : ℝ => X⁻¹ • (ideals F).theta χ.atPrime X) atTop (𝓝 b) := by
  have hi : χ.IsNormPow → χ = 1 := by
    rintro ⟨z, rfl⟩
    rw [HeckeChar.isUnitary_normPow] at un
    have e : z = Complex.I * z.im := by apply Complex.ext <;> simp [un]
    rw [e]
    have : z.im = 0 := by
      by_contra ne
      exact exclude _ ne (congrArg _ e)
    simp [this]
  have h := HeckePNT.character χ un hi
  refine ⟨fun f hf hc => ⟨fun t => ?_, hf.integrable_of_hasCompactSupport hc,
    h.vague (IdealTheorem.all F) (χ.atPrime_norm_le un) hf hc⟩, h.theta_limit⟩
  obtain ⟨b,hb⟩ := hc.bddAbove
  refine ((ideals F).finite_window (s := Set.Iic (b+t)) bddAbove_Iic).subset fun v hv =>
    sub_le_iff_le_add.mp (hb (subset_closure ?_))
  intro e
  change f (Real.log v.q - t) = 0 at e
  exact hv (by simp [e])

open TopologicalSpace

theorem meter (G : Type) [TopologicalSpace G] [Group G] [CompactSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] : Meter G := by
  let := metrizableSpaceMetric G
  let f : C(G × G, ℝ) := ⟨fun z => dist (z.2 * z.1) 1, by fun_prop⟩
  refine ⟨f.curry, (f.curry.continuous.isClosedEmbedding ?_).isEmbedding, ?_⟩
  · intro x y e
    have : dist (y⁻¹ * x) 1 = dist (y⁻¹ * y) 1 :=
      congrArg (fun g : C(G,ℝ) => g y⁻¹) e
    rw [inv_mul_cancel, dist_self, dist_eq_zero, inv_mul_eq_one] at this
    exact this.symm
  · have le (a x y) : dist (f.curry (a*x)) (f.curry (a*y)) ≤
        dist (f.curry x) (f.curry y) := by
      refine (ContinuousMap.dist_le dist_nonneg).mpr fun z => ?_
      change dist (dist (z * (a*x)) 1) (dist (z * (a*y)) 1) ≤ _
      rw [← mul_assoc, ← mul_assoc]
      exact (ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (f.curry x) (f.curry y))) (z*a)
    intro a x y
    exact (le a x y).antisymm (by simpa using le a⁻¹ (a*x) (a*y))

variable [PicardNet] [CompactSpace (PicZero F)]

private theorem near (neg : Bool) (d : PicZero F → PicZero F → ℝ)
    (hd : Continuous (Function.uncurry d)) (diag : ∀ c, d c c = 0)
    {S} (hS : S ∈ degreeOne F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ c, ∃ v ∈ S, |Real.log v.q - t| + |d (stamped neg v) c| < ε := by
  let f (x : PicZero F) := if neg then x⁻¹ else x
  have cont : Continuous f := by unfold f; split <;> fun_prop
  have loc c : ∃ U ∈ 𝓝 c, ∀ᶠ t in atTop, ∀ y ∈ U, ∃ v ∈ S,
      |Real.log v.q - t| + |d (stamped neg v) y| < ε := by
    have ev : ∀ᶠ z in 𝓝 (c,c), |d z.1 z.2| < ε/2 :=
      hd.abs.continuousAt.eventually (gt_mem_nhds (by simpa [diag] using half_pos he))
    rw [nhds_prod_eq] at ev
    obtain ⟨V, hV, U, hU, sub⟩ := mem_prod_iff.mp ev
    refine ⟨U, hU, ?_⟩
    have ne : (f ⁻¹' interior V).Nonempty :=
      ⟨f c, by cases neg <;> simpa [f] using (mem_interior_iff_mem_nhds.mpr hV)⟩
    filter_upwards [PicardNet.eventually (isOpen_interior.preimage cont) ne hS
      (show -(ε/2) < ε/2 by linarith)] with t ht y hy
    obtain ⟨v, hv, _, ⟨h,g⟩, mark⟩ := ht
    have close : |d (stamped neg v) y| < ε/2 :=
      @sub (stamped neg v, y) ⟨interior_subset mark, hy⟩
    have close' : |Real.log v.q - t| < ε/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨v, hv, by linarith⟩
  choose U nh hit using loc
  obtain ⟨s, _, cover⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => nh x
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun x _ => hit x)] with t ht c
  obtain ⟨x,hx,hc⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ c))
  exact ht x hx _ hc

theorem hit [IsGalois ℚ F] (neg : Bool) (d : PicZero F → PicZero F → ℝ)
    (hd : Continuous (Function.uncurry d)) (diag : ∀ c, d c c = 0)
    (s : Finset Nat.Primes) :
    Hit neg d s := by
  let S := {v : FinPlace F | Split F v.p ∧ v.p ∉ s}
  have av : ∀ᶠ v in degreeOne F, v.p ∉ s := by
    have all : ∀ᶠ v in degreeOne F, ∀ p ∈ s, v.p ≠ p :=
      (eventually_all_finite s.finite_toSet).mpr fun p _ =>
        Filter.Eventually.degreeOne (by
          exact (FinPlace.finite_over F p).subset fun _ h => not_not.mp h)
    exact all.mono fun v hv h => hv _ h rfl
  have hS : S ∈ degreeOne F := split_degreeOne.and av
  obtain ⟨_, a⟩ := (near neg d hd diag hS one_pos).exists
  obtain ⟨w, hw, _⟩ := a 1
  let g (t : ℝ) (c : PicZero F) (v : FinPlace F) :=
    |Real.log v.q - t| + |d (stamped neg v) c|
  have h (t c) : ∃ v ∈ S, g t c v < sInf (g t c '' S) + Real.exp (-t) := by
    obtain ⟨_, ⟨v,hv,rfl⟩, l⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image (g t c) ⟨w, hw⟩)
      (lt_add_of_pos_right _ (Real.exp_pos (-t)))
    exact ⟨_,hv,l⟩
  choose u mem lt using h
  refine ⟨u, mem, fun ε he => ?_⟩
  filter_upwards [near neg d hd diag hS (half_pos he),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (half_pos he))]
    with t vt exp c
  obtain ⟨v,hv,b⟩ := vt c
  have bd : BddBelow (g t c '' S) :=
    ⟨0, by rintro _ ⟨_,_,rfl⟩; unfold g; positivity⟩
  have bound : sInf (g t c '' S) < ε/2 := (csInf_le bd ⟨v,hv,rfl⟩).trans_lt b
  exact (lt t c).trans ((add_lt_add bound exp).trans_eq (add_halves ε))

end OAI.NumberTheory.Langlands.PNT.Targets
