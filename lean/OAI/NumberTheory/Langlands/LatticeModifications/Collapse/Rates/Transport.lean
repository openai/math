module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Lift.Tiny
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Line
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Barrier transport of tiny bounds along a vertical segment
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
open Lab Euler Filter Topology
open scoped NNRat
variable {C : TriCat} {ι : Type} {L : Lab ι} {P : L.Chart C}
  {z : ι → ℂ} {D : ℕ}
variable {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
  {A : Action C E} {v : E → ι → ℝ}
variable {r : List E} {M : C → ℂ} {K T : ℝ}
open Set

private lemma tendsto_rat' :
    Tendsto (fun t : ℚ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℚ≥0 => (t : ℝ)) := continuous_algebraMap ℚ≥0 ℝ
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using h.tendsto 0

public lemma tendsto_rat :
    Tendsto (fun t : ℚ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_rat',
    eventually_mem_nhdsWithin.mono fun t ht => (show 0 < (t : ℝ) from NNRat.cast_pos.mpr ht)⟩

/-- Price comparison with finite multiplicative mass loss. -/
public lemma change_controls {R S : Price C} {c : ℝ}
    (k : A.liftId.Controls R r M K) (kn : 0 ≤ K)
    (h : ∀ X, R.mass X ≤ c * S.mass X) :
    A.liftId.Controls S r M (K * c) := by
  filter_upwards [k] with t ht X x
  rw [mul_assoc]
  exact (ht X x).trans (mul_le_mul_of_nonneg_left (h X) kn)

private lemma open_controls (A : Action C E) (r : List E) (M : C → ℂ) :
    IsOpen {p : Price C × ℝ | ∃ c, 0 ≤ c ∧ c < p.2 ∧ A.liftId.Controls p.1 r M c} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨c, cn, cp, k⟩
  have e : Tendsto (fun t : ℝ => c * Real.exp t) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (Real.continuous_exp.tendsto 0).const_mul c
  obtain ⟨d, dp, h⟩ := (eventually_mem_nhdsWithin.and (e.eventually (gt_mem_nhds cp))).exists
  filter_upwards [(continuous_fst.tendsto p).eventually (p.1.eventually_close dp),
    (continuous_snd.tendsto p).eventually (lt_mem_nhds h)] with q close lt
  exact ⟨_, by positivity, lt, change_controls k cn close.symm.mass⟩

private lemma barrier (tn : 0 ≤ T) (kn : 0 ≤ K) {R : ℝ → Price C}
    (cont : ContinuousOn R (Icc 0 T))
    (goal : A.liftId.Tiny (R T) r M K)
    (step : ∀ x ∈ Icc 0 T, ∀ W > K, ∃ d : ℝ,
      ∀ᶠ (t : ℚ≥0) in 𝓝[>] 0, ∀ B ≥ W,
        A.liftId.Controls (R (x+t)) r M B →
        A.liftId.Controls (R x) r M (B * (1 + 200*(d*t)^2))) :
    A.liftId.Tiny (R 0) r M K := by
  intro k hk
  let ε := (k-K)/(1+T)
  have ep : 0 < ε := div_pos (by linarith) (by positivity)
  let W := K + ε
  have kw : K < W := lt_add_of_pos_right _ ep
  let B (x : ℝ) := W + ε * (T-x)
  have b0 : B 0 = k := by
    unfold B W
    have eq : ε * (1+T) = k-K := div_mul_cancel₀ _ (by positivity)
    linear_combination eq
  let S := Icc 0 T ∩ {x | ¬ ∃ c, 0 ≤ c ∧ c < B x ∧ A.liftId.Controls (R x) r M c}
  have bc : Continuous B := by unfold B; fun_prop
  have cs : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((cont.prodMk bc.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
      (open_controls A r M).isClosed_compl) inter_subset_left
  by_contra bad
  have sn : S.Nonempty := by
    refine ⟨0, ⟨le_rfl, tn⟩, ?_⟩
    rintro ⟨c, -, h, k⟩
    exact bad (k.mono (h.le.trans b0.le))
  obtain ⟨x, ⟨hx, bx⟩, max⟩ := cs.exists_isMaxOn sn continuousOn_id
  have xt : x < T := by
    refine hx.2.lt_or_eq.resolve_right ?_
    rintro rfl
    obtain ⟨c, kc, cw⟩ := exists_between kw
    exact bx ⟨_, kn.trans kc.le, by simpa [B] using cw, goal c kc⟩
  obtain ⟨d, est⟩ := step x hx W kw
  have next : Tendsto (fun t : ℚ≥0 => x + (t : ℝ)) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_rat'.const_add x
  have loss : Tendsto (fun t : ℚ≥0 => B (x+t) * (200*d^2*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((bc.tendsto x).comp next).mul (tendsto_rat'.const_mul (200*d^2))
  obtain ⟨t, tp, fee, xt', kstep⟩ := (eventually_mem_nhdsWithin.and
    ((loss.eventually (gt_mem_nhds ep)).and
      ((next.eventually (ge_mem_nhds xt)).and est))).exists
  have tp' : 0 < (t : ℝ) := NNRat.cast_pos.mpr tp
  have up : x < x + t := lt_add_of_pos_right _ tp'
  have good : ∃ c, 0 ≤ c ∧ c < B (x+t) ∧ A.liftId.Controls (R (x+t)) r M c := by
    by_contra h
    exact up.not_ge (max (show x+t ∈ S from ⟨⟨hx.1.trans up.le, xt'⟩, h⟩))
  obtain ⟨c, cn, cb, bound⟩ := good
  have bn := cn.trans cb.le
  have wb : W ≤ B (x+t) :=
    le_add_of_nonneg_right (mul_nonneg ep.le (sub_nonneg.mpr xt'))
  refine bx ⟨_, ?_, ?_, kstep _ wb (bound.mono cb.le)⟩
  · positivity
  · change B (x+t) * _ < ε at fee
    have eq : B (x+t) + ε*t = B x := by unfold B; ring
    linear_combination (t:ℝ)*fee + eq

@[expose] public def lens (A : Action C E) (p : Price C) : A.liftId.Lens :=
  ⟨p, p, ⟨A.liftId.exact_F, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩⟩

variable [Price.InitialAPI]

public lemma cheap (b : P.Bench D) (slide : Slide A P v) (hz : z ∈ L.tube) :
    (lens A (P.price z)).Cheap := by
  intro d δ dp
  obtain ⟨c, cp, est⟩ := bench_cr b hz (v d)
  have tend := tendsto_rat'.const_mul c
  rw [mul_zero] at tend
  filter_upwards [tendsto_rat.eventually est, tend.eventually (ge_mem_nhds dp)]
    with t cr tδ p X low
  have disp := slide.display hz (t • d)
  rw [slide.smul, map_smul] at disp
  exact disp.low ((cr.horizontal.mono tδ).low low)

/-- Backward transport of tiny bounds along a vertical segment.
Two modes: section (with overlap bound), and thin (no overlap). -/
public lemma transport (b : P.Bench D) (slide : Slide A P v)
    (tn : 0 ≤ T) (kn : 0 ≤ K)
    (q : ι → ℝ) (hz : ∀ t ∈ Icc 0 T, z - t • ic q ∈ L.tube)
    (add : C.AddOn (Joint A.liftId.Supported r) M)
    (mode :
      (∃ d, q = v d ∧ ∀ t ∈ Icc 0 T,
        A.liftId.Tiny (P.price (z-t • ic q)) (d :: r) M K)
      ∨ (∃ d ∈ r, SlidesThin A P d q))
    (goal : A.liftId.Tiny (P.price (z-T • ic q)) r M K) :
    A.liftId.Tiny (P.price z) r M K := by
  rw [show z = z - (0 : ℝ) • ic q by simp]
  apply barrier tn kn (R := fun t => P.price (z - t • ic q))
    (b.cont.comp (by fun_prop) (fun t => hz t)) goal
  intro x hx W kw
  obtain ⟨c, cp, est⟩ := bench_cr b (hz x hx) q
  have fee := cheap b slide (hz x hx)
  refine ⟨c, ?_⟩
  simp only [add_smul, ← sub_sub]
  have wn := kn.trans kw.le
  rcases mode with ⟨d, rfl, overlap⟩ | ⟨d, hd, thin⟩
  · obtain ⟨j, kj, jw⟩ := exists_between kw
    have gap : Tendsto (fun t : ℚ≥0 => W * (1-12*(c*t))) (𝓝[>] 0) (𝓝 W) := by
      simpa using ((((tendsto_rat'.const_mul c).const_mul 12).const_sub 1).const_mul W)
    filter_upwards [eventually_mem_nhdsWithin, tendsto_rat.eventually est,
      overlap x hx j kj, gap.eventually (le_mem_nhds jw)] with t tp cr ov gj B wb
    have disp := slide.display (hz x hx) (t • d)
    rw [slide.smul, map_smul] at disp
    apply cr.section_step fee add (wn.trans wb) tp disp _ ov
    exact le_trans gj (mul_le_mul_of_nonneg_right wb (by linarith only [cr.small]))
  · filter_upwards [tendsto_rat.eventually est] with t cr B wb
    obtain ⟨e, ep, snug⟩ := thin _ (hz x hx) (-(t : ℝ)) _ (pow_pos cr.pos 2)
    apply cr.thin_step fee add (wn.trans wb) ep
    rw [map_smul, neg_smul, ← sub_eq_add_neg] at snug
    exact fun X on => snug X (on.get hd)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
