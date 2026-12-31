module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Plug
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Stands

/-! Cell symmetry keeps its tangent law. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Filter
open scoped Topology
variable [Wind L] [SlopeTensor B.R] {p : Set L.Pt → B.R.Place} {V : Set L.Pt} {s : ℝ}

lemma Imprints.mass {f} (h : Imprints p V s f) (c : Cell V) (hs : 0 ≤ s) :
    s * (p V).weight ≤ f.mass := by
  obtain ⟨g,a⟩ := (fare_realizer L).sends f
  exact sub_nonneg.mp ((h.delta a hs c) ▸ Gauge.delta_nonneg ..)

lemma Imprints.gust_sent {f} (h : Imprints p V s f) (z : L.Z)
    {g} (a : Gauge.Sent (gust z).c f g) :
    Imprints p ((z • ·) ⁻¹' V) (z.scale * s) g := by
  intro w U u k
  have d := h (z*w) U u (fun x hx => by
    rw [mem_preimage, mul_smul]
    exact k hx)
  rw [TimeGroup.scale_mul, mul_comm z.scale, mul_assoc] at d
  rw [a.rank]
  exact d.iso ((realizer L).c.iso ((gust_pair z w _).some.symm.trans
    ((gust w).c.iso a.iso.some)))

lemma Cheap.seq (h : Cheap p V) (c : Cell V) (hs : 0 < s) :
    ∃ f : ℕ → Gauge L.H, (∀ n, Imprints p V s (f n)) ∧
      Tendsto (fun n => (f n).mass) atTop (𝓝 (s * (p V).weight)) := by
  obtain ⟨u,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f b d using fun n => h _ _ hs (pos n)
  refine ⟨f,d,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (d n).mass c hs.le) b⟩
  simpa using t.const_add (s * (p V).weight)

lemma bills (c : Cell V) (hs : 0 ≤ s)
    {f : ℕ → Gauge L.H} (d : ∀ n, Imprints p V s (f n))
    (m : Tendsto (fun n => (f n).mass) atTop (𝓝 (s * (p V).weight))) (X) :
    Tendsto (fun n => (f n).bill X) atTop
      (𝓝 (B.R.deg ((realizer L).c X ⊗ₒ ((p V).lock s).quot))) := by
  choose g a using fun n => (fare_realizer L).sends (f n)
  have l : Gauge.Lands g ((p V).lock s) :=
    (tendsto_sub_nhds_zero_iff.mpr m).congr
      (fun n => ((d n).delta (a n) hs c).symm)
  exact (l.bill _).congr (fun n => ((fare_realizer L).bill (a n) (.refl _)).trans (one_mul _))

lemma Cheap.inv_deg (h : Cheap p V) (c : Cell V) (hs : 0 < s)
    (z : L.Z) (sc : z.scale = 1) (e : (z • ·) ⁻¹' V = V) (X) :
    B.R.deg ((realizer L).c ((gust z).c X) ⊗ₒ ((p V).lock s).quot)
      = B.R.deg ((realizer L).c X ⊗ₒ ((p V).lock s).quot) := by
  obtain ⟨f,d,m⟩ := h.seq c hs
  choose g a using fun n => (fare_gust z).sends (f n)
  have d' (n) : Imprints p V s (g n) := by
    simpa [sc,e] using (d n).gust_sent z (a n)
  refine tendsto_nhds_unique ?_ (bills c hs.le d m X)
  refine (bills c hs.le d' (m.congr fun n => ?_) _).congr (fun n => ?_)
  · rw [(fare_gust z).mass (a n), sc, one_mul]
  · simpa [sc] using (fare_gust z).bill (a n) (.refl ((gust z).c X))

lemma Cheap.inv_lens [HaveSpectrum] [B.Valid] [T.Valid]
    (h : Cheap p V) (c : Cell V) (A : Lens L (p V))
    (z : L.Z) (sc : z.scale = 1) (e : (z • ·) ⁻¹' V = V) :
    ((p V).rawLaw.map A.f).map (z • ·) = (p V).rawLaw.map A.f := by
  have cz : Continuous ((z • ·) ∘ A.f) := (continuous_const_smul z).comp A.cont
  rw [Measure.map_map (by fun_prop) A.cont.measurable]
  have : ((p V).rawLaw.map A.f).InnerRegular := .map_of_continuous A.cont
  have : ((p V).rawLaw.map ((z • ·) ∘ A.f)).InnerRegular := .map_of_continuous cz
  refine Lens.measure_ext (fun X => ?_)
  have ct := WireSys.SubRightAct.Pt.continuous_apply (D := L.D) X
  rw [integral_map cz.measurable.aemeasurable ct.aestronglyMeasurable,
    integral_map A.cont.measurable.aemeasurable ct.aestronglyMeasurable]
  simp only [Function.comp_apply, L.structured.acts.smul_apply, A.read]
  refine tendsto_nhds_unique ?_ ((p V).shrink _)
  refine ((p V).shrink _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  erw [h.inv_deg c hs z sc e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
