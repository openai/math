module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Drift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Extract
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Call
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price
import OAI.NumberTheory.Langlands.ED.Pairing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Attainment from slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac

variable [Division] {d : Type} [Fintype d] {R : Arith}


open scoped InnerProductSpace Analysis.Langlands.Frobenius _root_.Topology

attribute [local instance] heightInner rankCC


variable [R.Full] {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)} {s : Scalar R} {close : Bool}
  {Y : Type} [MeasurableSpace Y] {P : R.N}



omit [Division] in
private theorem rect_unique {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure (Y × X)} {f g : Y × X → H}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ {A B}, MeasurableSet A → MeasurableSet B →
      ∫ v in A ×ˢ B, f v ∂μ = ∫ v in A ×ˢ B, g v ∂μ) :
    f =ᵐ[μ] g := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hg
  have hu : ∫ v, f v ∂μ = ∫ v, g v ∂μ := by simpa using h .univ .univ
  intro E he hfin
  clear hfin
  induction E, he using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty => simp
  | basic _ H =>
    obtain ⟨A,ha,B,hb,rfl⟩ := H
    exact h ha hb
  | compl _ hm ih => rw [setIntegral_compl hm hf, setIntegral_compl hm hg, ih, hu]
  | iUnion _ hd hm ih =>
    rw [integral_iUnion hm hd hf.integrableOn, integral_iUnion hm hd hg.integrableOn]
    exact tsum_congr ih

def embed (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (close : Bool) :
    D.heightRep s close →ₗᵢ[ℝ] s.H :=
  ⟨(D.sub.height s close).subtype.restrictScalars ℝ, fun _ => rfl⟩

def dropHeight (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (close : Bool) :
    s.H →L[ℝ] D.heightRep s close :=
  (D.sub.height s close).orthogonalProjectionOnto.restrictScalars ℝ

variable [PencilExtension.{0}] [Division.Laws]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [FiniteDimensional ℝ V] [BorelSpace V]
  {r : Label (R.nIncl P ⊗ₒ R.nIncl P) (Rotation V)}
  {u : Label (R.nIncl P) (Rotation V)}
  (K : Setting s r u)

section

variable [StandardBorelSpace Y] {F Fz : FramedList (R.nIncl P) d Y} {z : TimeGroup G}

include K

omit [MeasurableSpace V] [BorelSpace V] in
theorem Cohere.density (k : Motion D s close) (hf : F.Valid s r) (hz : Fz.Valid s r)
    (h : Cohere D s close z F Fz)
    (v : Valuation s F.full (F.color u)) (w : Valuation s Fz.full (Fz.color u))
    (x : d → ℂ) :
    (F.color u).law = (Fz.color u).law ∧
    ∀ᵐ b ∂(F.color u).law,
      scaled (embed D s close) z (dropHeight D s close (v.vec b x)) = w.vec b x := by
  have eq : (F.color u).law = (Fz.color u).law := by
    apply Measure.ext_prod
    intro E U he hu
    rw [← ofReal_measureReal (μ := _) (s := _), (h.rectangle_lift K k hf hz he hu x).1,
      ofReal_measureReal]
  refine ⟨eq, ?_⟩
  let L := (scaled (embed D s close) z).comp (dropHeight D s close)
  have hw := w.integrable x
  rw [← eq] at hw
  refine rect_unique (L.integrable_comp (v.integrable x)) hw ?_
  intro E U he hu
  obtain ⟨b,ha,hb⟩ := (h.rectangle_lift K k hf hz he hu x).2
  change ∫ a in E ×ˢ U, L (v.vec a x) ∂(F.color u).law = _
  rw [L.integral_comp_comm (v.integrable x).integrableOn, ← v.charge x (he.prod hu), ha,
    eq, ← w.charge x (he.prod hu), hb]
  change scaled (embed D s close) z ((D.sub.height s close).orthogonalProjectionOnto (b : s.H)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, scaled_apply]
  rw [boost, smul_apply, Complex.coe_smul]
  rfl

end

include K

omit [PencilExtension] [Division.Laws] [MeasurableSpace V] [BorelSpace V] in
theorem Setting.law_same [StandardBorelSpace Y]
    {F F' : FramedList (R.nIncl P) d Y} (hf : F.Valid s r) (h : F.Same F') :
    (F.color u).law = (F'.color u).law := by
  obtain ⟨i,hi⟩ := h
  let j := i.tensor (.refl (R.nIncl P))
  have k : (u.lcyl _).iso j = u.lcyl _ :=
    Meter.ext fun _ _ => (wires R).ten.lcyl_iso i _
  rw [← Meter.iso_law (F.color u) j]
  congr 1
  unfold FramedList.color enrichRaw
  rw [← k, ← hi]
  exact (K.joint hf).push_prod _

variable {a : Type} [Fintype a] {p : TimeMode G}
  {S : Set (Columns p d V)} {ref : Test (R.nIncl P) a V}
  (href : Reference s r ref)
  {e : V →ₗᵢ[ℝ] s.H} (m : Model s u ref e.toContinuousLinearMap)

section

variable {M : p.Mat} {c : ℝ} {j : d}
  {F : FramedList (R.nIncl P) Unit (Columns p d V)}
  (h : GoodSlot s r ref S M c j F)
  (v : Valuation s F.full (F.color u))

include h

omit [PencilExtension] [Division.Laws] [BorelSpace V] in
theorem GoodSlot.support_color : ∀ᵐ b ∂(F.color u).law, b.1 ∈ S := by
  have k := h.support
  rw [K.law_left h.valid] at k
  exact ae_of_ae_map measurable_fst.aemeasurable k

omit [BorelSpace V] in
theorem GoodSlot.cost :
    ∫ b, ‖v.vec b 1‖ ^ 2 ∂(F.color u).law ≤
      c * ∫ b, ‖coord b j 1‖ ^ 2 ∂(F.color u).law := by
  apply (v.norm_sq _).trans
  have ez : gram F.full 1 1 = gram F.A 1 1 :=
    h.valid.horizontal.gram_spect K.valid K.edge.weak.pos _ _
  have hc : Continuous (fun y : Columns p d V => ‖y j 1‖ ^ 2) := by fun_prop
  rw [v.paints.price_univ (v.full.family v.valid), ez, h.total,
    K.law_left h.valid, integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  simp [coord_apply]

include href m

theorem GoodSlot.corr (hk : IsCompact S) (b : p.Mat) :
    (∫ y, ⟪coord y j M, coord y j b⟫_ℝ ∂(F.color u).law) ≤
      ∫ y, ⟪v.vec y 1, e (coord y j b)⟫_ℝ ∂(F.color u).law := by
  obtain ⟨w, hw⟩ := m.reads
  have := v.prob
  have := w.prob
  obtain ⟨T,hT,hs⟩ := href.compact
  have k := K.fst href.valid
  refine corr_of_mixed e ⟨S,hk,h.support_color K⟩ ⟨T,hT,k.quasiMeasurePreserving.ae hs⟩
    (k.quasiMeasurePreserving.ae href.spans) (v.memLp 1) j M b ?_
  intro x E he r'
  have hz := h.mixed x E he
  erw [show (fun i => (x i : ℂ)) = row x from rfl,
    K.price_rel h.valid href.valid _ _ he, v.mixed w 1 (row x) _ (measurable_rel he),
    K.law_rel h.valid href.valid, setIntegral_map he _ measurable_rel.aemeasurable] at hz
  · refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_)) (hz.trans ?_)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with y hy
      rw [← realMark_mark x, hy.1 (mark x)]
      rfl
    · refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only [rel,r']
      rw [coord_apply, sample_apply, rowEval_cast]
      exact rel_inner ..
  · apply Continuous.aestronglyMeasurable
    simp_rw [← rowEval_cast, ← Rotation.clm_apply]
    fun_prop

end

include href m

theorem Ready.predict [Nonempty d] (k : Motion D s close) (hk : IsCompact S)
    {mat : TimeGroup G → p.Mat} {c : TimeGroup G → ℝ}
    (h : Ready D s close r ref S mat c) :
    ∃ μ : Measure (Columns p d V × Rotation V), IsProbabilityMeasure μ ∧
      (∀ᵐ b ∂μ, b.1 ∈ S) ∧
      ∀ j, ∃ f, Predict e (embed D s close) μ j mat c f := by
  obtain ⟨F, hf, hw, hc⟩ := h
  let v (z j) := (Valuation.exists_valuation K.valid
    (K.full (hf z j).valid) (K.paints (hf z j).valid)).some
  obtain ⟨i⟩ := ‹Nonempty d›
  refine ⟨_, (v 1 i).prob, (hf 1 i).support_color K, fun j => ?_⟩
  rw [K.law_same (hf 1 i).valid (hw i j)]
  let f := fun b => dropHeight D s close ((v 1 j).vec b 1)
  have hd z := (hc z j).density K k (hf 1 j).valid (hf z j).valid (v 1 j) (v z j) 1
  refine ⟨f, (dropHeight D s close).comp_memLp' ((v 1 j).memLp 1), fun z => ?_, fun z => ?_⟩
  · obtain ⟨eq, ha⟩ := hd z
    rw [eq] at ha ⊢
    refine le_trans (integral_congr_ae ?_).le ((hf z j).cost K (v z j))
    exact ha.mono fun _ h => congrArg (fun x => ‖x‖ ^ 2) h
  · obtain ⟨eq, ha⟩ := hd z
    rw [eq] at ha ⊢
    refine le_trans ((hf z j).corr K href m (v z j) hk _) (integral_congr_ae ?_).ge
    filter_upwards [ha] with b hb
    unfold f
    rw [hb]

theorem HasSlots.attains (k : Motion D s close)
    (h : HasSlots D s close r ref p d) :
    (D.heightRep s close).Attains p (Fintype.card d) := by
  cases isEmpty_or_nonempty d
  · exact ⟨d, inferInstance, 0, le_rfl, linearIndependent_empty_type, isEmptyElim⟩
  obtain ⟨S, hk, mat, c, ht, hm, hr⟩ := h
  choose μ hp hs hv using fun n => (hr n).predict K href m k hk.compact
  choose f hf using hv
  exact attains_of_predict e _ (D.unitary_heightRep s close) hk ht hm hs hf

omit K href m

theorem slotProof [Concentration] : SlotAPI := by
  constructor
  intro R _ G _ _ P d a V _ _ _ _ _ _ _ D s close r ref p hs hm hr hu href hc h
  obtain ⟨u, hu, eq⟩ := hu
  have k : Setting s r u := ⟨hs,hr,hu,eq⟩
  obtain ⟨e,m⟩ := k.model href
  have hi := m.isometry_of_firm k href m.call hc
  let e' : V →ₗᵢ[ℝ] s.H := ⟨e, hi.norm_map_of_map_zero (map_zero e)⟩
  exact HasSlots.attains (e := e') k href m hm h

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
