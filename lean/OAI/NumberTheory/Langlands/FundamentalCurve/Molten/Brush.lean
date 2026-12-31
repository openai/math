module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Balance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.Profile.CoverLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Extend the expected-contact budget estimate from smooth to Borel
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open Profile _root_.MeasureTheory Filter TimeGroup Topology ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]
variable {μ : Measure (TimeGroup G)}

private theorem tendsto_sumWave (fin : FiniteOffOne μ)
    {a b : ℕ → Profile G} {f g F J : Profile G}
    (sep : Disjoint (tsupport F) (tsupport J))
    (ha : ∀ᵐ x ∂kappa G, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hb : ∀ᵐ x ∂kappa G, Tendsto (fun n => b n x) atTop (𝓝 (g x)))
    (fac : ∀ n, a n ≤ F) (gbc : ∀ n, b n ≤ J) :
    Tendsto (fun n => sumWave μ (a n) (b n)) atTop (𝓝 (sumWave μ f g)) := by
  apply tendsto_integral_of_dominated_convergence (pairing F J)
  · exact fun i => (continuous_pairing ..).aestronglyMeasurable
  · exact integrable_pairing F J fin sep
  · intro i
    filter_upwards with x
    rw [Real.norm_of_nonneg (pairing_nonneg ..)]
    exact pairing_mono (fac _) (gbc _) _
  · filter_upwards with x
    exact (tendsto_interaction_of_dominated ha hb (Eventually.of_forall fac)
      (Eventually.of_forall gbc) x).const_mul _

omit [Group G] [IsTopologicalGroup G] in
private theorem covers (F : Profile G) {u} (o : IsOpen u) (s : tsupport F ⊆ u) :
    ∃ H : Profile G, F ≤ H ∧ LowerSemicontinuous H ∧ tsupport H ⊆ u := by
  obtain ⟨H,h⟩ := fillsRoofs_continuous F.isRoof_shadow
  have sub : Prod.fst '' F.shadow ⊆ u := by rintro _ ⟨p,hp,rfl⟩; exact s (F.fst_shadow hp)
  obtain ⟨n,hn⟩ := (h.eventually_tsupport o sub).exists
  exact ⟨_, fun x => (F.le_roof_shadow x).trans (h.le n x), h.lsc n, hn⟩

variable [LengthComplete R.G] [EvalRank] [RankQuotients.{0}]
  {l : t.Label G} {p : Nat.Primes} {w : ℝ}

omit [T2Space G] [SecondCountableTopology G] in
private theorem tendsto_average
    (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses)
    (hw : 0 ≤ w) (d : ℝ)
    {f g : Profile G} {a b : ℕ → Profile G}
    (ha : Tendsto a atTop (𝓝 f)) (hb : Tendsto b atTop (𝓝 g)) :
    Tendsto (fun n => average l p w d (a n) (b n)) atTop (𝓝 (average l p w d f g)) := by
  have := ht.places.spec hp
  refine Tendsto.div_const ?_ _
  apply tendsto_integral_of_dominated_convergence (fun _ => max d 0 * (t.T w).rank)
  · exact fun i => (ic ..).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    filter_upwards with e
    rw [Real.norm_of_nonneg (contact_nonneg e)]
    exact (e.overlap_le (P.spec p) d (t.T w) _ _).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (rk_nonneg _)) (le_max_right ..))
  · filter_upwards with e
    have co := (hl.kernel_laws ht hw).continuous
    have h := ((e.continuous_overlap (P.spec p) d (t.T w)).tendsto _).comp <|
      ((co.tendsto f).comp ha).prodMk_nhds ((co.tendsto g).comp hb)
    exact h

theorem via_paint (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses)
    (hw : 0 ≤ w) (d : ℝ) (fin : FiniteOffOne μ)
    {Q : Profile G → Prop} (fill : FillsRoofs Q)
    (price : ∀ a b c, Q a → Q b → Q c →
      Disjoint (tsupport ((a+b : Profile G).toFun)) (tsupport c) →
      (a+b).mass + c.mass < w →
      average l p w d (a+b) c - average l p w d a c ≤ sumWave μ b c)
    (F J : Profile G) (sep : Disjoint (tsupport F) (tsupport J))
    (broad : F.mass + J.mass < w) :
    Bounds (average l p w d) μ F J := by
  obtain ⟨u,v,ou,ov,su,sv,uv⟩ := normal_separation (isClosed_tsupport _) (isClosed_tsupport _) sep
  obtain ⟨H,fh,lh,sh⟩ := covers F ou su
  obtain ⟨K,jk,lk,sk⟩ := covers J ov sv
  have dis := uv.mono sh sk
  intro f f' g le fp gp
  obtain ⟨a,qa,ha,ta,_⟩ := paint fill (le.trans (fp.trans fh)) lh
  obtain ⟨b,qb,hb,tb,be⟩ := paint fill (show f'-f ≤ H from tsub_le_self.trans (fp.trans fh)) lh
  obtain ⟨c,qc,hc,tc,ce⟩ := paint fill (gp.trans jk) lk
  have plus : Tendsto (fun n => a n + b n) atTop (𝓝 f') := by
    simpa [add_tsub_cancel_of_le le] using ta.add tb
  refine le_of_tendsto_of_tendsto ((tendsto_average ht hl hp hw d plus tc).sub
    (tendsto_average ht hl hp hw d ta tc)) (tendsto_sumWave fin dis be ce hb hc) ?_
  have hlt : f'.mass + g.mass < w :=
    (add_le_add (mass_le_mass fp) (mass_le_mass gp)).trans_lt broad
  filter_upwards [(((continuous_mass.tendsto _).comp plus).add
    ((continuous_mass.tendsto _).comp tc)).eventually (gt_mem_nhds hlt)] with n hn
  refine price (a n) (b n) (c n) (qa n) (qb n) (qc n) ?_ hn
  refine dis.mono (closure_mono ?_) (profile_support_mono (hc n))
  intro x hx
  by_contra h
  have hx0 : H x = 0 := not_not.mp h
  exact hx (by
    rw [Profile.add_apply, le_antisymm ((ha n x).trans_eq hx0) ((a n).nonneg x),
      le_antisymm ((hb n x).trans_eq hx0) ((b n).nonneg x), add_zero])

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
