module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Alignment
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Pulse.Echo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
/-!
# Evaluated lens readings

Using finite additivity only: the ordinary law induced on kernel values by
a lens is the distribution of the response over evaluations. And marker
rectangles that locally contradict the kernel response have length zero.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections
open scoped Ac
open Arith

/-- Integrated evaluated length, in rank units. -/
theorem rk_window {R : Arith} (P : PrimePlaces R) {p a b X} (U : Sb (P.reduce p a b X)) :
    rk U = (P.place p).weight *
      ∫ e, e.len U.obj ∂(P.place p).law := by
  rw [(P.place p).integral_len (((P.place p).isLocal_reduce a b X).of_monic U.incl_monic),
    Place.len, mul_div_cancel₀ _ (P.place p).weight_pos.ne', rk_sb]

namespace Pulse

variable {R : Arith} {P : PrimePlaces R}
variable {M V : Type} [MeasurableSpace M] [MetricSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompactSpace M] [BorelSpace M]
  {L : ℝ}
variable {c : Pulse P M V L} (v : c.Valid)

namespace Valid

include v

variable {p : Nat.Primes} {j : ℤ} {d : ℕ} {B C : Box L} {r : ℝ}


theorem len_cell_zero (h : (c.τ d).Reads c.U p j B C r)
    (e : (P.place p).Eval) {S} (hS : MeasurableSet S) (hb : c.Bound p e j S)
    {T : Set (M × M)} (hT : MeasurableSet T)
    (bad : ∀ x y, (x,y) ∈ T → c.K x y ∉ S) :
    e.len (((c.τ d).lensPair P p r B C).cell T).obj = 0 :=
  le_antisymm
    ((eval_mono e (((c.τ d).lensPair P p r B C).cell_mono hT
      (v.continuousK.measurable hS.compl) (fun _ => bad _ _))).trans_eq (hb d h))
    (e.len_nonneg _)

theorem len_rect_zero (h : (c.τ d).Reads c.U p j B C r)
    (e : (P.place p).Eval) {S} (hS : MeasurableSet S) (hb : c.Bound p e j S)
    {F G : Set M} (hF : MeasurableSet F) (hG : MeasurableSet G)
    (bad : ∀ x ∈ F, ∀ y ∈ G, c.K x y ∉ S) :
    e.len (P.sp p 0 r (c.τ d).base (((c.τ d).mark B).cell F) ⊓
      P.sp p 0 r (c.τ d).base (((c.τ d).mark C).cell G)).obj = 0 := by
  rw [← (v.valid d).lensPair_rect h hF hG]
  exact v.len_cell_zero h e hS hb (hF.prod hG) fun x y t => bad x t.1 y t.2

variable [EvalRank] [(P.spec p).Good]

theorem lens_law (h : (c.τ d).Reads c.U p j B C r)
    {f} (mf : Measurable f) (hb : ∀ e, c.Bound p e j {f e}) :
    ((c.τ d).lensPair P p r B C).law.map (fun xy => c.K xy.1 xy.2) =
      (P.place p).law.map f := by
  let m := (c.τ d).lensPair P p r B C
  have : IsProbabilityMeasure m.law := (v.valid d).lensPair_prob h
  have full (e : (P.place p).Eval) : e.len m.carrier.obj = r * B.mass := by
    rw [(v.valid d).lensPair_carrier h, len_sp e h.pos, (v.valid d).rk_slot h.src.le,
      v.mult, one_mul]
  ext T hT
  rw [Measure.map_apply v.continuousK.measurable hT, Measure.map_apply mf hT]
  let S := (fun xy : M × M => c.K xy.1 xy.2) ⁻¹' T
  have hS : MeasurableSet S := v.continuousK.measurable hT
  have point (e : (P.place p).Eval) :
      e.len (m.cell S).obj = (f ⁻¹' T).indicator (fun _ => r * B.mass) e := by
    by_cases he : f e ∈ T
    · rw [indicator_of_mem (show e ∈ f ⁻¹' T from he), ← full e]
      refine le_antisymm (eval_mono _ (m.cell_le _)) ?_
      have z : e.len (m.cell Sᶜ).obj = 0 :=
        v.len_cell_zero h e (measurableSet_singleton _) (hb e) hS.compl
          fun x y hi (k : c.K x y = f e) => hi (show c.K x y ∈ T from k.symm ▸ he)
      have l := eval_sup_le e (m.cell S) (m.cell Sᶜ)
      rwa [m.cell_sup_compl hS, z, add_zero] at l
    · rw [indicator_of_notMem (show e ∉ f ⁻¹' T from he)]
      exact v.len_cell_zero h e (measurableSet_singleton _) (hb e) hS
        fun x y hi (k : c.K x y = f e) => he (k ▸ (show c.K x y ∈ T from hi))
  have k := rk_window P (m.cell S)
  rw [funext point, integral_indicator_const _ (mf hT), smul_eq_mul,
    (v.valid d).lensPair_rk_cell h hS, v.mult, one_mul] at k
  change m.law S = _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply mul_left_cancel₀
    (mul_pos (mul_pos (P.place p).weight_pos h.pos) B.mass_pos).ne'
  exact k.trans (by rw [measureReal_def]; ring)


/-- Lower bound for same-marker overlap. If large compact subevents on
opposite sides cannot coincide at the evaluation, the same-side overlap
nearly covers the first-wire marker piece. -/
theorem rect_lower (h : (c.τ d).Reads c.U p j B C r)
    (e : (P.place p).Eval) {S} (hS : MeasurableSet S) (hb : c.Bound p e j S)
    {F G s : Set M} (hs : MeasurableSet s) (hF : MeasurableSet F) (hG : MeasurableSet G)
    (fs : F ⊆ s)
    (bad : ∀ x ∈ F, ∀ y ∈ G, c.K x y ∉ S) :
    r * (B.mass * c.σ.real F - C.mass * c.σ.real (sᶜ \ G)) ≤
      e.len (P.sp p 0 r (c.τ d).base (((c.τ d).mark B).cell s) ⊓
        P.sp p 0 r (c.τ d).base (((c.τ d).mark C).cell s)).obj := by
  let m := (c.τ d).lensPair P p r B C
  let l T := e.len (m.cell T).obj
  let X := s ×ˢ s
  let Y := F ×ˢ (sᶜ \ G)
  let Z := F ×ˢ G
  have k := hs.compl.diff hG
  have aux : l (Prod.fst ⁻¹' F) ≤ l X + (l Y + l Z) := by
    have sub : Prod.fst ⁻¹' F ⊆ X ∪ (Y ∪ Z) := by
      rintro ⟨x,y⟩ hx
      by_cases hy : y ∈ s
      · exact .inl ⟨fs hx, hy⟩
      by_cases g : y ∈ G
      · exact .inr (.inr ⟨hx,g⟩)
      exact .inr (.inl ⟨hx,hy,g⟩)
    have mY := hF.prod k
    have mZ := hF.prod hG
    refine (eval_mono e (m.cell_mono (measurable_fst hF)
      ((hs.prod hs).union (mY.union mZ)) sub)).trans ?_
    rw [m.cell_union (hs.prod hs) (mY.union mZ), m.cell_union mY mZ]
    exact (eval_sup_le ..).trans (add_le_add le_rfl (eval_sup_le ..))
  have z : l Z = 0 := v.len_cell_zero h e hS hb (hF.prod hG)
    fun x y i => bad x i.1 y i.2
  have y : l Y ≤ r * (C.mass * c.σ.real (sᶜ \ G)) := by
    unfold l
    rw [(v.valid d).lensPair_rect h hF k]
    refine (eval_mono _ inf_le_right).trans ?_
    rw [len_sp e h.pos, (v.valid d).rk_cell h.tgt k, v.mult, one_mul]
  have fst : l (Prod.fst ⁻¹' F) = r * (B.mass * c.σ.real F) := by
    unfold l
    rw [← m.cell_fst hF, (v.valid d).lensPair_fst h,
      (v.valid d).markAt_cell h.mem h.src h.pos,
      len_sp e h.pos, (v.valid d).rk_cell h.src hF, v.mult, one_mul]
  rw [← (v.valid d).lensPair_rect h hs hs, mul_sub]
  rw [fst, z, add_zero] at aux
  exact sub_le_iff_le_add.mpr (aux.trans (add_le_add le_rfl y))

omit [EvalRank] in
theorem compact_inner {s : Set M} (hs : MeasurableSet s) {a ε : ℝ}
    (ha : 0 < a) (he : 0 < ε) :
    ∃ F ⊆ s, IsCompact F ∧ a * c.σ.real (s \ F) < ε := by
  have := v.prob
  obtain ⟨F,fs,hF,h⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top c.σ _)
    (ENNReal.ofReal_pos.mpr (div_pos he ha)).ne'
  exact ⟨F,fs,hF,(lt_div_iff₀' ha).mp
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp h)⟩

/-- Marker matching across an echo germ, at sufficiently shallow depths. -/
theorem match_echo [TangentAPI] (valid : P.ValidOn c.U) (fit : B.mass < (c.τ d).width)
    {s : Set M} (hs : MeasurableSet s) {γ : ReturnGerm P} (echo : c.Echo γ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ),
      γ.distance (c.τ d).base b (fun _ => ((c.τ d).mark B).cell s)
        (fun n => ((c.τ d).mark (B.shift (-γ.time + -n))).cell s) ≤ b * ε := by
  have := v.prob
  have hsmall : 0 < ε/6 := by positivity
  obtain ⟨A,tr,_,near⟩ := exists_trim B (c.σ.real s) hsmall
  obtain ⟨F,fs,hF,hf⟩ := v.compact_inner hs A.mass_pos hsmall
  obtain ⟨G,gs,hG,hg⟩ := v.compact_inner hs.compl B.mass_pos hsmall
  have sep := v.separateK hF hG (disjoint_left.mpr fun _ i j => gs j (fs i))
  have lim := echo.tone.star
  rw [star_one] at lim
  filter_upwards [Ioc_mem_nhdsGT (mul_pos (sub_pos.mpr tr.age) A.band.lower_pos)]
    with b hb
  have tv := v.valid d
  refine distance_le γ (m := B.mass * c.σ.real s) hb.1
    (fun _ => by rw [tv.rk_cell fit hs, v.mult, one_mul])
    (fun _ => by rw [tv.rk_cell ((mass_shift ..).trans_lt fit) hs, v.mult, mass_shift, one_mul]) ?_
  filter_upwards [γ.tendsto_prime.eventually v.cofinite, lim.eventually sep,
    germ_lens γ tr hb.1 hb.2] with i hp bad lens
  have good := valid.spec hp
  refine ⟨good, ?_⟩
  have lo := v.rect_lower (d := d)
    ⟨lens,hp,tr.mass_lt.trans fit, (mass_shift ..).trans_lt fit⟩
    i.2.evaluation (measurableSet_singleton _) (v.minus _ _) hs
    hF.measurableSet hG.measurableSet fs bad
  rw [mass_shift] at lo
  refine (le_trans (mul_le_mul_of_nonneg_left ?_ lens.pos.le) lo).trans ?_
  · rw [measureReal_sdiff fs hF.measurableSet] at hf
    linarith only [near,hf,hg]
  · exact eval_mono _ (inf_le_inf_right _
      ((P.spec _).sp_mono _ _ _ (tv.mark_mono tr.le fit s)))

end Valid
end Pulse
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
