module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canopy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Absorb
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Badge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Slope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy
import OAI.Analysis.Langlands.Energy.Control
import OAI.NumberTheory.Langlands.TimeGroup.Box
import OAI.NumberTheory.Langlands.LieInstance

/-! Energy, slope, and pixel resolution for the leaf interface. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open FundamentalCurve LieQuotient Angular Tiles TimeGroup Analysis.Langlands.Energy Set Real _root_.Filter

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}
    {r : Ribbon c.sky} {b : Band} {h : q ≤ c.q} {m : ℕ} {C P : ℝ}

private theorem resolutions (s : Side) (hb : b.Good)
    {E : GField} {hf : artin T.K E ≤ c.q} {ι : Type} [Fintype ι] [Nonempty ι]
    {tag : c.sky.Z → ι} (hm : ∀ i, MeasurableSet {z | tag z = i})
    (small : ∀ v ∈ r.support b, ∀ z, tag v = tag z →
      Close h P v z ∧ toArtin hf z.2 = toArtin hf v.2) :
    ∃ rep, Resolved h P hf (pixel (r.slot s b) hm) rep := by
  have ex (i : ι) :
      ∃ v ∈ r.support b, ∀ z ∈ r.support b, tag z = i → tag v = tag z := by
    by_cases h : ∃ v ∈ r.support b, tag v = i
    · obtain ⟨v, hv, e⟩ := h
      exact ⟨v, hv, fun _ _ e' ↦ e.trans e'.symm⟩
    exact ⟨(.ofAdd (b.t+b.w), r.g), ⟨⟨lt_add_of_pos_right _ hb.wp, le_rfl⟩, r.g_mem⟩,
      fun z hz e ↦ (h ⟨z,hz,e⟩).elim⟩
  choose v hv hv' using ex
  let px := pixel (r.slot s b) hm
  have hi (i : ι) (z) (hz : (px.shape i).thick z ≠ 0) :
      z ∈ r.support b ∧ tag z = i ∧ (px.shape i).thick z = (r.slot s b).thick z := by
    simp only [px, pixel, thick_veil, indicator, mem_ofPred] at hz ⊢
    split
    · rename_i e
      rw [ite_eq_left e] at hz
      exact ⟨r.mem_support hz, e, rfl⟩
    · rename_i e
      exact (hz (ite_eq_right e)).elim
  have hs (i : ι) :
      tsupport (px.shape i).thick.toFun ⊆
        {z | Close h P (v i) z} ∩ {z | toArtin hf z.2 = toArtin hf (v i).2} := by
    apply closure_minimal
    · intro z hz
      exact small _ (hv i) z (hv' i z (hi i z hz).1 (hi i z hz).2.1)
    apply IsClosed.inter
    · exact (isClosed_expBox (G := q.G) (exp (-4*P))).preimage
        ((TimeGroup.map (projOfLE h)).continuous.comp ((continuous_const (y := (v i)⁻¹)).mul continuous_id))
    · exact isClosed_eq ((toArtin hf).continuous.comp continuous_snd) continuous_const
  exact ⟨v, {
    supported := fun i z h ↦ (r.thick_ne_zero hb s).mpr (hi i z h).1
    mem i := (r.thick_ne_zero hb s).mpr (hv i)
    strict i _ h := (hi i _ h).2.2
    close i _ h := (hs i h).1
    label i _ h := (hs i h).2 }⟩

private theorem pixels (hC : StageBudget q C) (hr : Based h r)
    (s : Side) (b : Band) {D : ℝ} (hD : 1 ≤ D)
    (hP : 1 ≤ P) (hm : Absorbs m (16*C*((4*D+2)+1)) 3)
    (g : GapGrid q.G D (4*P) (|b.t|+1))
    {E : GField} (hf : artin T.K E ≤ c.q)
    (hd : PNT.logRD E ≤ P ^ 2) :
    ∃ (px : Pixel (r.slot s b)) (rep : px.pane → c.sky.Z), b.Good →
      Resolved h P hf px rep ∧
      (∀ i, (px.shape i).Regular) ∧ ∑ i, (px.shape i).energy ≤ b.cost s m P := by
  classical
  let proj := TimeGroup.map (projOfLE h)
  let tag (z : c.sky.Z) := (g.code (proj z), toArtin hf z.2)
  let : Fintype E.G := Fintype.ofFinite _
  let : Nonempty (Fin g.n × E.G) := ⟨tag 1⟩
  have ht : ∀ i, MeasurableSet {z | tag z = i} := by
    rintro ⟨i,k⟩
    simp only [tag, Prod.mk.injEq, ofPred_and]
    exact ((measurableSet_singleton i).preimage
      (g.measurable.comp proj.continuous.measurable)).inter
      (isClosed_eq ((toArtin hf).continuous.comp continuous_snd)
        continuous_const).measurableSet
  refine ⟨pixel _ ht, ?_⟩
  by_cases hb : b.Good
  swap; · exact ⟨fun _ ↦ 1, fun h ↦ (hb h).elim⟩
  have small : ∀ v ∈ r.support b, ∀ z, tag v = tag z →
      Close h P v z ∧ toArtin hf z.2 = toArtin hf v.2 := by
    intro v hv z e
    simp only [tag, Prod.mk.injEq] at e
    refine ⟨?_, e.2.symm⟩
    rw [Close, map_mul, map_inv, neg_mul]
    apply g.small _ e.1
    change |v.1.toAdd| ≤ _
    obtain ⟨hv₁,hv₂⟩ := hv.1
    rw [abs_le]
    constructor
    · linarith only [hv₁, neg_le_abs b.t]
    · linarith only [hv₂, hb.ws, le_abs_self b.t]
  obtain ⟨rep, hrp⟩ := resolutions s hb ht small
  refine ⟨rep, fun _ ↦ ⟨hrp, ?_⟩⟩
  obtain ⟨f, hf₁, hf₂⟩ := badge hr
  have hbud := (hC.artin c h E hf).budget (g.control.prodMk hf₂)
  obtain ⟨hreg, hsum⟩ := pixel_pay r s hb
    (fun z w e ↦ hf₁ _ _ (congrArg Prod.snd (congrArg Prod.fst e)))
    hbud ht
    (fun z w e ↦ Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp e).1).1 (Prod.ext_iff.mp e).2)
  refine ⟨hreg, hsum.trans ?_⟩
  have hp := (zero_le_one.trans hP)
  have he : max (D * (4*P)) 0 + 1 + PNT.logRD E ≤ (4*D+2)*(1+P)^2 := by
    have hD' := zero_le_one.trans hD
    rw [max_eq_left (by positivity)]
    nlinarith [mul_nonneg hD' (sq_nonneg P)]
  linarith only [hm.tariff_le r s (zero_le_one.trans hC.one_le) (by linarith only [hD]) hb hp he,
    cost_nonneg s hb m hp]

variable [HaveScene] [B.Valid] [T.Valid]

/-- Remaining leaf fee estimate. -/
@[expose] public def Offers (q : LieQuotient T.K) (m : ℕ) : Prop :=
  ∀ [B.R.NeutralTensor] {c : Backdrop T} [c.Valid] {h : q ≤ c.q} {r : Ribbon c.sky},
    Based h r →
    ∀ {S : Static} {F : Surface c.sky S}, F.SlotLaw →
    ∀ {a : MountOp S B.R}, a.Valid →
    ∀ {A : T.Atlas} [A.Valid] [A.Unit] {D : LowDeck (c.seat A) a F}, D.Good →
    ∀ (s : Side) {b : Band}, b.Good → ∀ {P : ℝ}, 1 ≤ P →
    (zones h P).Pays F (r.slot s b) P m (b.cost s m)

/-- Other fields of Canopy hold for all sufficiently large m. -/
public theorem crown (q : LieQuotient T.K) :
    ∀ᶠ m in atTop, Offers q m → Canopy q m := by
  obtain ⟨C,hC⟩ := stageBudget q
  obtain ⟨D,hD,hgrid⟩ := (GeometryAPI.geometry q.G).gapGrid
  filter_upwards [eventually_absorbs (16*C*(0+1)) 3, eventually_absorbs
    (16*C*((4*D+2)+1)) 3] with m hm hm'
  have htariff {K : Sky} (r : Ribbon K) (s : Side) {b : Band} (hb : b.Good) :
      4 * tariff r s b 0 C ≤ b.cost s m :=
    hm.tariff_le _ _ (zero_le_one.trans hC.one_le) le_rfl hb le_rfl (by simp)
  intro ho
  refine ⟨?_, ?_, ?_, @ho⟩
  · intro c h r hr s b hb
    obtain ⟨f, hf, hfc⟩ := badge hr
    obtain ⟨hreg, he⟩ := slot_pay r s hb hf ((hC.mesh c h).budget hfc)
    exact ⟨hreg, he.trans (by linarith only [htariff r s hb, cost_nonneg s hb m le_rfl])⟩
  · intro c h r hr S F he s b hb A x
    obtain ⟨f,hf,hfc⟩ := badge hr
    exact slope c.energy_congr s hb hf ((hC.mesh c h).budget hfc)
      (htariff r s hb) (cost_nonneg _ hb _ le_rfl) he x
  · intro c h r hr P hP E hf hd s b
    obtain ⟨g⟩ := hgrid (4*P) (by linarith only [hP]) (|b.t|+1)
    exact pixels hC hr s b hD hP hm' g hf hd

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
