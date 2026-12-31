module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Focus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Placement
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Zoom
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Width
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.MeterScore
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.ED.Diagram.Proj
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# HN laws in a rigid model

Use finite-additive zooming on slices to identify HN calls with calls
of latent score.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac Topology

attribute [local instance] rankCC heightInner

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} [R.Full] {P : R.B} {s : Scalar R}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V]
  {r : Label (P ⊗ₒ P) (Rotation V)} {u : Label P (Rotation V)}
  {F : Test P d V} {B : Test P d' V}
  {e : V →L[ℝ] s.H}

section Idem

variable {C : Ac} {A X Y Z : C}

def isoImage {i : Mor X A} {p : Mor A X} {j : Mor Y A} {r : Mor A Y}
    (x : i ≫ₐ p = aid _) (y : j ≫ₐ r = aid _) (e : p ≫ₐ i = r ≫ₐ j) : IsoA X Y where
  hom := i ≫ₐ r
  inv := j ≫ₐ p
  hom_inv := by rw [Mor.seq_assoc, ← Mor.seq_assoc r, ← e, Mor.seq_assoc, x]; simpa
  inv_hom := by rw [Mor.seq_assoc, ← Mor.seq_assoc p, e, Mor.seq_assoc, y]; simpa

omit [Division] in
private theorem orth {i : Mor X A} {p : Mor A X} {j : Mor Y A} {r : Mor A Y}
    (x : i ≫ₐ p = aid _) (y : j ≫ₐ r = aid _) (h : (p ≫ₐ i) ≫ₐ (r ≫ₐ j) = 0) :
    i ≫ₐ r = 0 := by
  have k := congrArg (fun f => i ≫ₐ f ≫ₐ r) h
  simp [Mor.seq_assoc, y] at k
  rw [← Mor.seq_assoc, x] at k
  simpa using k

def isoSum {i : Mor X A} {p : Mor A X} {j : Mor Y A} {r : Mor A Y}
    {k : Mor Z A} {t : Mor A Z}
    (x : i ≫ₐ p = aid _) (y : j ≫ₐ r = aid _) (z : k ≫ₐ t = aid _)
    (e : t ≫ₐ k = (p ≫ₐ i) + (r ≫ₐ j))
    (h : (p ≫ₐ i) ≫ₐ (r ≫ₐ j) = 0)
    (h' : (r ≫ₐ j) ≫ₐ (p ≫ₐ i) = 0) : IsoA Z (bip X Y) :=
  isoImage (j := bip.desc i j) (r := bip.lift p r) z
    (by
      apply bip.ext_out <;> apply bip.ext_in <;>
        simp [Mor.seq_assoc, x, y, orth x y h, orth y x h'])
    (by rw [bip.lift_desc, e])

end Idem

section Slice

variable {A : Diagram d R.B} {S : Type} [MeasurableSpace S] {m : A.EMeter S}
  (pm : A.Paints m) (h : A.Determined)

include pm h

theorem call_univ (W) (t : ℝ) :
    Bundle.dPlus (A.slice m univ W) t = Bundle.dPlus (A W) t :=
  Bundle.dPlus_iso _ _ (R.obj.iso (isoImage ((A.part m univ).id W)
    (j := aid _) (r := aid _) (by simp) ((pm.proj_univ h W).trans (by simp)))) _

theorem call_union {E F} (he : MeasurableSet E) (hf : MeasurableSet F)
    (d : Disjoint E F) (W) (t : ℝ) :
    Bundle.dPlus (A.slice m (E ∪ F) W) t =
      Bundle.dPlus (A.slice m E W) t + Bundle.dPlus (A.slice m F W) t := by
  erw [← Bundle.dPlus_bip]
  have k {G H} (hg : MeasurableSet G) (hh : MeasurableSet H) (d : Disjoint G H) :
      A.proj m G W ≫ₐ A.proj m H W = 0 := by
    rw [← pm.proj_inter h hg hh, d.inter_eq, pm.proj_empty h]
  let i := isoSum ((A.part m E).id W) ((A.part m F).id W) ((A.part m (E ∪ F)).id W)
    (pm.proj_union h he hf d W) (k he hf d) (k hf he d.symm)
  exact Bundle.dPlus_iso _ _ ((R.obj.iso i).trans (R.obj.bipIso _ _)) _

theorem call_map {Y : Type} [MeasurableSpace Y] {f : S → Y} (hf : Measurable f)
    {E} (he : MeasurableSet E) (W) (t : ℝ) :
    Bundle.dPlus (A.slice (m.map f hf) E W) t = Bundle.dPlus (A.slice m (f ⁻¹' E) W) t :=
  Bundle.dPlus_iso _ _ (R.obj.iso (isoImage ((A.part _ _).id W) ((A.part _ _).id W)
    (pm.proj_map h hf he W))) _

end Slice

omit [Division] in
theorem spread_mul (A : R.Bundle) :
    spread A * brank A = A.dAbs A.avg := by
  by_cases h : A.rank = 0
  · have z (B : R.Bundle) (e : B.rank = 0) : IsZeroA B.obj :=
      R.rk_eq_zero_bundle.mp ((R.rank_iso B.iso).trans e)
    have g : (A.bip A).rank = 0 :=
      (R.rank_bip _ _).trans (show A.rank + A.rank = 0 by rw [h, add_zero])
    have k := A.dAbs_iso (A.bip A) ((z A h).iso (z _ g)) A.avg
    rw [Bundle.dAbs_bip] at k
    rw [show brank A = 0 from h]
    linarith
  · exact div_mul_cancel₀ _ h

omit [Division] in
theorem le_spread (A : R.Bundle) (t : ℝ) {y : ℝ} (h0 : 0 ≤ y) (hy : A.deg - t * A.rank ≤ y) :
    A.dPlus t - y ≤ spread A * brank A := by
  rw [spread_mul]
  rcases le_total A.avg t with h | h
  · exact (sub_le_self _ h0).trans ((A.dPlus_antitone h).trans (A.dPlus_le_dAbs _))
  · exact (sub_le_sub_left hy _).trans ((A.dNeg_monotone h).trans (A.dNeg_le_dAbs _))

namespace Model

variable [PencilExtension.{0}] (m : Model s u F e) (q : ℚ) (x : d → ℤ) (t : ℝ)

include m

local notation "μ" => Meter.law (F.color u)
local notation "sl" => F.full.slice (F.color u)
local notation "W" => theta q x
local notation "f" => latent e q x
local notation "g" => fun a => max (f a - t) 0

theorem net {E} (he : MeasurableSet E) :
    bdeg (sl E W) - t * brank (sl E W) =
    brank (F.full 0) * ∫ a in E, f a - t ∂μ := by
  have hi := (m.tight.memLp (continuous_latent e q x) 1).integrable le_rfl
  rw [m.degree q x he, m.rank he, integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul]
  ring

variable [Division.Laws] [Concentration]

theorem call_slice {E} (he : MeasurableSet E) :
    Bundle.dPlus (sl E W) t = brank (F.full 0) * ∫ a in E, g a ∂μ := by
  let α := fun I => Bundle.dPlus (sl I W) t - brank (F.full 0) * ∫ a in I, g a ∂μ
  have hc := continuous_latent e q x
  have hi : Integrable g μ :=
    (m.tight.memLp ((hc.sub continuous_const).max continuous_const) 1).integrable le_rfl
  have gn (a) : 0 ≤ g a := le_max_right _ _
  have add {I J} (hI : MeasurableSet I) (hJ : MeasurableSet J) (d : Disjoint I J) :
      α (I ∪ J) = α I + α J := by
    unfold α
    rw [call_union m.paints (m.full.determined m.valid) hI hJ d, setIntegral_union d hJ
      hi.integrableOn hi.integrableOn]
    ring
  have pos {I} (hI : MeasurableSet I) : 0 ≤ α I := by
    let D := {a | t < f a}
    have hd : MeasurableSet D := measurableSet_lt measurable_const hc.measurable
    rw [← inter_union_sdiff I D, add (hI.inter hd) (hI.diff hd) disjoint_inf_sdiff]
    apply add_nonneg
    · unfold α
      have eq : ∫ a in I ∩ D, g a ∂μ = ∫ a in I ∩ D, f a - t ∂μ :=
        setIntegral_congr_fun (hI.inter hd) fun _ ha => max_eq_left (sub_nonneg.mpr (le_of_lt ha.2))
      rw [eq, ← m.net q x t (hI.inter hd)]
      exact Bundle.dNeg_nonneg _ _
    · unfold α
      have eq : ∫ a in I \ D, g a ∂μ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun _ ha =>
          max_eq_right (sub_nonpos.mpr (le_of_not_gt ha.2))
      rw [eq, mul_zero, sub_zero]
      exact Bundle.dPlus_nonneg _ _
  have le {I} (hI : MeasurableSet I) :
      α I ≤ spread (sl I W) * brank (F.full 0) * (μ).real I := by
    rw [mul_assoc, mul_comm (brank _), ← m.rank hI W]
    apply le_spread _ _ (mul_nonneg (brank_nonneg _) (integral_nonneg gn))
    change bdeg _ - t * brank _ ≤ _
    rw [m.net q x t hI]
    apply mul_le_mul_of_nonneg_left _ (brank_nonneg _)
    exact integral_mono ((m.tight.memLp (hc.sub continuous_const) 1).integrable le_rfl).integrableOn
      hi.integrableOn (fun _ => le_max_left _ _)
  have z {I} (hI : MeasurableSet I) (h : (μ).real I = 0) : α I = 0 :=
    le_antisymm (by simpa [h] using le hI) (pos hI)
  refine sub_eq_zero.mp (le_antisymm ?_ (pos he))
  by_contra! h
  obtain ⟨K, hK, hr⟩ := m.tight
  obtain ⟨a, _, δ, hd, ha⟩ := zoom_positive measurable_id hK hr add z he h
  choose X hX hiX hp hx using fun i : {I // I ∈ 𝓝 a} => ha i.val i.prop
  have lim := (m.focus X hiX hp (fun i => (hX i).trans inter_subset_right) W).mul_const
    (brank (F.full 0))
  rw [zero_mul] at lim
  have : Nonempty {I // I ∈ 𝓝 a} := ⟨⟨_,univ_mem⟩⟩
  have : IsCodirectedOrder {I // I ∈ 𝓝 a} :=
    ⟨fun i j => ⟨⟨_, inter_mem i.prop j.prop⟩, inter_subset_left, inter_subset_right⟩⟩
  obtain ⟨i, hi⟩ := (lim.eventually (gt_mem_nhds hd)).exists
  exact (hx i).not_ge (((div_le_iff₀ (hp i)).mpr (le (hiX i))).trans (le_of_lt hi))

theorem call : LatentCall s u F e := by
  intro q x t
  have h := m.call_slice q x t .univ
  rwa [call_univ m.paints (m.full.determined m.valid), setIntegral_univ] at h

end Model

variable [PencilExtension.{0}]

omit [R.Full] in
private theorem mask_cell {A : Diagram d R.B} {W}
    {Y : Type} [MeasurableSpace Y] {m : A.EMeter Y}
    (pm : A.Paints m) (ha : s.Family univ A) (i : Mask A W) {E} (he : MeasurableSet E) :
    i.iso.sub ((pm.width ha W).cell E) = m.cell E := by
  let f w := R.gen.map (A.proj m E w)
  have k {w v} (a : Division.Arrow w v) :
      R.gen.map (A.map a) ≫ₐ f v = f w ≫ₐ R.gen.map (A.map a) := by
    dsimp [f]
    rw [← AF.map_seq, ← AF.map_seq, Diagram.nat_proj m E trivial trivial a]
  have sq : i.iso.hom ≫ₐ f 0 = f W ≫ₐ i.iso.hom := by
    rcases i.section_cmp with ⟨a,eq⟩ | ⟨a,eq⟩
    · rw [← eq, k]
    · have h := k a
      rw [eq] at h
      apply i.iso.inv_epic.cancel.mp
      rw [← Mor.seq_assoc, i.iso.inv_hom, ← Mor.seq_assoc, h, Mor.seq_assoc, i.iso.inv_hom]
      simp
  rw [pm.width_cell ha W he]
  conv => rhs; rw [← pm.width_zero ha, pm.width_cell ha _ he]
  change i.iso.hom.push (f W).range = (f 0).range
  rw [← Mor.range_seq, ← sq, i.iso.hom_epic.range_seq]

namespace Model

variable [Division.Laws] [Concentration] (m : Model s u F e)

include m

theorem gt (q x) (i : Mask F.full (theta q x)) (t) :
    i.gt t = (F.color u).cell {a | t < latent e q x a} := by
  let f := latent e q x
  have hf := (continuous_latent e q x).measurable
  let W := theta q x
  have ha := m.full.family m.valid
  let A := R.asBundle (F.full W)
  let M := m.paints.width ha W
  have eq : (M.map f hf).score = A.hn := by
    apply Degree.eq_hn_of_gt
    intro t
    rw [Meter.gt_score, Meter.cell_map _ measurableSet_Ioi]
    let E := f ⁻¹' Ioi t
    have he : MeasurableSet E := hf measurableSet_Ioi
    change A.d (M.cell E) - ↑(t * rk (M.cell E)) = ↑(A.degree.profit t)
    dsimp only [A,M]
    rw [← Bundle.dPlus_eq_profit, m.call q x t, m.paints.d_cell ha W he,
      m.paints.width_cell ha W he, ← Diagram.slice_proj_rank, ← EReal.coe_sub, m.net q x t he,
      ← integral_indicator he]
    congr 3
    ext a
    by_cases h : t < f a
    · rw [indicator_of_mem (show a ∈ E from h), max_eq_left (sub_nonneg.mpr h.le)]
    · rw [indicator_of_notMem (show a ∉ E from h), max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  change i.iso.sub (A.hn.gt t) = _
  rw [← eq, Meter.gt_score, Meter.cell_map _ measurableSet_Ioi]
  exact mask_cell m.paints ha i (hf measurableSet_Ioi)

theorem calibrated (K : Setting s r u) (h : F.Valid s r) (hi : Isometry e) :
    Calibrated F where
  firm := m.call.firm K h hi
  gt q x i t := by
    have he : MeasurableSet {y | t < score q x (y : d → V)} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [m.gt, ← (K.read_left h).map_eq, Meter.cell_map _ he]
    simp_rw [latent_eq hi]
    rfl
  slice q x t E he := by
    rw [K.law_left h, setIntegral_map he (by fun_prop) measurable_fst.aemeasurable,
      ← (K.read_left h).map_eq, call_map m.paints (m.full.determined m.valid) measurable_fst he,
      m.call_slice q x t (measurable_fst he)]
    simp_rw [latent_eq hi]

end Model

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
