module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Isometry
public import OAI.NumberTheory.Langlands.ED.LocalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Zoom
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ED.Diagram.Rank
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus

/-!
# Zooming the densities

In a rigid model, localizing in smaller and smaller neighborhoods
of any point gives vanishing spread at any width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac Topology

variable {R : Arith}


theorem spread_neutral {A : R.Bundle} (h : A.Neutral) : spread A = 0 := by
  obtain ⟨hd, ht⟩ := A.neutral_iff_tilt.mp h
  have eq := ht.antisymm (by
    rw [Bundle.tiltSup_eq_bonus]
    exact le_iSup_of_le ⊤ (by simp [hd]))
  simp [spread, Bundle.dAbs, Bundle.dNeg, Bundle.avg, hd, Bundle.dPlus, eq]

theorem neutral_retract {A B : R.B} (h : Bundle.Neutral B)
    {i : Mor A B} {p : Mor B A} (e : i ≫ₐ p = aid _) :
    Bundle.Neutral A := by
  let f := R.obj.map i
  let g := R.obj.map p
  have eq : f ≫ₐ g = aid _ := by
    unfold f g; rw [← AF.map_seq, e, AF.map_aid]
  have hf : f.Monic := Mor.Monic.of_seq (g := g) (by rw [eq]; exact (IsoA.refl _).hom_monic)
  have hg : g.Epic := Mor.Epic.of_seq (f := f) (by rw [eq]; exact (IsoA.refl _).hom_epic)
  apply Bundle.neutral_iff.mpr
  apply h.obj.of_monic hf
  have hd := (h.obj.deg_ker_range h.obj (g ≫ₐ f)).2
  rw [Mor.range_seq, hg.range, Mor.push_top, R.deg_range_of_monic hf] at hd
  exact hd

variable [Division] {d : Type} [Fintype d] {A : Diagram d R.B}

theorem slice_neutral {Y : Type} [MeasurableSpace Y] (h : Bundle.Neutral (A 0))
    (m : Label (A 0) Y) (E) : Bundle.Neutral (A.slice m E 0) :=
  neutral_retract h ((A.part m E).id 0)


section Unit

variable [PencilExtension.{0}] {s : Scalar R} (hs : s.Valid)

include hs

private theorem gram_scale (ha : s.Horizontal A) (x : d → ℂ) (c : ℂ) :
    (gram A (c • x) (c • x)).re = ‖c‖ ^ 2 * (gram A x x).re := by
  rw [ha.gram_smul_left hs, ha.gram_smul_right hs, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [sq]

private theorem gram_parallelogram (ha : s.Horizontal A) (x y : d → ℂ) :
    (gram A (x + y) (x + y)).re + (gram A (x - y) (x - y)).re =
      2 * ((gram A x x).re + (gram A y y).re) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y]
  simp only [ha.gram_add_left hs, ha.gram_add_right hs,
    ha.gram_smul_left hs, ha.gram_smul_right hs,
    map_neg, map_one, neg_mul, one_mul, Complex.add_re, Complex.neg_re]
  ring


variable [Division.Laws] [R.Full]

private theorem deficit_triangle (ha : s.Horizontal A) (x y : d → ℂ) :
    (gram A (x + y) (x + y)).re - ‖s.vec A (x + y)‖ ^ 2 ≤
      2 * (((gram A x x).re - ‖s.vec A x‖ ^ 2) + ((gram A y y).re - ‖s.vec A y‖ ^ 2)) := by
  have h := ha.norm_sq_le hs (x - y)
  rw [map_sub] at h
  rw [map_add]
  linarith [parallelogram_law_with_norm (𝕜 := ℂ) (s.vec A x) (s.vec A y),
    gram_parallelogram hs ha x y]

variable {ι : Type} {l : Filter ι} (F : ι → Diagram d R.B)

theorem extend_bounds (hf : ∀ i, s.Horizontal (F i))
    (h : ∀ t : d → ℤ, let x := row t
      (∃ C, ∀ᶠ i in l, (gram (F i) x x).re ≤ C) ∧
      Tendsto (fun i => (gram (F i) x x).re - ‖s.vec (F i) x‖ ^ 2) l (𝓝 0))
    (x : d → ℂ) :
    (∃ C, ∀ᶠ i in l, (gram (F i) x x).re ≤ C) ∧
      Tendsto (fun i => (gram (F i) x x).re - ‖s.vec (F i) x‖ ^ 2) l (𝓝 0) := by
  have hm : x ∈ Submodule.span ℂ (range row) := by
    classical
    have : (⊤ : Submodule ℂ (d → ℂ)) ≤ Submodule.span ℂ (range row) := by

      rw [← (Pi.basisFun ℂ d).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      funext; simp [row, Pi.single_apply]
    exact this trivial
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨t,rfl⟩ := hx; exact h t
  | zero =>
    rw [← show row (0 : d → ℤ) = 0 from by ext; simp [row]]
    exact h _
  | add x y _ _ hx hy =>
    obtain ⟨⟨C,hC⟩, hx⟩ := hx
    obtain ⟨⟨D,hD⟩, hy⟩ := hy
    refine ⟨⟨2 * (C+D), ?_⟩, ?_⟩
    · filter_upwards [hC,hD] with i hi hj
      have hk : 0 ≤ (gram (F i) (x-y) (x-y)).re := ((hf i).gram_nonneg hs _).1
      linarith [ gram_parallelogram hs (hf i) x y]
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ((hx.add hy).const_mul 2))
        (fun i => sub_nonneg.mpr ((hf i).norm_sq_le hs _))
        (fun i => deficit_triangle hs (hf i) x y)
  | smul c x _ hx =>
    obtain ⟨⟨C,hC⟩, hx⟩ := hx
    simp_rw [fun i => gram_scale hs (hf i) x c,
      map_smul, norm_smul, mul_pow, ← mul_sub]
    exact ⟨⟨_, hC.mono (fun _ hi => mul_le_mul_of_nonneg_left hi (sq_nonneg _))⟩,
      by simpa using hx.const_mul (‖c‖ ^ 2)⟩

end Unit


namespace Model

variable {s : Scalar R} {P : R.B}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V]
  {u : Label P (Rotation V)}
  {F : Test P d V} {e : V →L[ℝ] s.H}
  (m : Model s u F e)

include m

local notation "μ" => Meter.law (F.color u)
local notation "sl" => F.full.slice (F.color u)

theorem full : s.Horizontal F.full := m.reads.choose.full

theorem valid : s.Valid := m.reads.choose.valid

theorem paints : F.full.Paints (F.color u) := m.reads.choose.paints

theorem price (x : d → ℤ) {E} (he : MeasurableSet E) :
    (μ).real E * (gram (sl E) (row x) (row x)).re =
    ∫ a in E, ‖e (sample a (mark x))‖ ^ 2 ∂μ := by
  obtain ⟨v,hv⟩ := m.reads
  have k := v.price (row x) he
  simp [Diagram.price, Complex.real_smul] at k
  exact k.trans (integral_congr_ae (ae_restrict_of_ae (hv.mono fun _ ha => ha.2 x)))

theorem charge (x : d → ℤ) {E} (he : MeasurableSet E) :
    (μ).real E • s.vec (sl E) (row x) =
    ∫ a in E, e (sample a (mark x)) ∂μ := by
  obtain ⟨v,hv⟩ := m.reads
  rw [← realMark_mark]
  exact (v.charge _ he).trans
    (integral_congr_ae (ae_restrict_of_ae (hv.mono fun _ ha => ha.1 (mark x))))


variable [PencilExtension.{0}]

theorem rank {E} (he : MeasurableSet E) (W) :
    brank (sl E W) = (μ).real E * brank (F.full 0) := by
  rw [m.paints.slice_rank (m.full.family m.valid) he]
  exact Diagram.measure_eq (A := F.full) _ _

variable [R.Full]

theorem degree (q : ℚ) (x : d → ℤ) {E} (he : MeasurableSet E) :
    bdeg (sl E (theta q x)) =
    brank (F.full 0) * ∫ a in E, latent e q x a ∂μ := by
  have k := m.paints.price_step (m.full.family m.valid) he
    (fun i => (x i : GaussRat)) q 0
  have z : bdeg (sl E 0) = 0 := (slice_neutral m.neutral _ _).deg
  have r : GaussRat.toComplex ∘ (fun i => (x i : GaussRat)) = row x := by
    funext; simp [row]
  rw [z, zero_add, r, sub_zero] at k
  unfold theta latent
  rw [← k, integral_const_mul, ← m.price x he]
  simp [Diagram.price, Complex.real_smul]
  ring


variable [FiniteDimensional ℝ V] [BorelSpace V]

variable {a : Swatch d V}
  (E : {U : Set (Swatch d V) // U ∈ 𝓝 a} → Set (Swatch d V))
  (he : ∀ i, MeasurableSet (E i)) (hp : ∀ i, 0 < (F.color u).law.real (E i))
  (hE : ∀ i, E i ⊆ i.1)
include he hp hE

omit [PencilExtension] [R.Full] in
private theorem focus_row (x : d → ℤ) :
    let y (b : Swatch d V) := e (sample b (mark x))
    Tendsto (fun i => s.vec (sl (E i)) (row x)) atBot (𝓝 (y a)) ∧
    Tendsto (fun i => (gram (sl (E i)) (row x) (row x)).re) atBot (𝓝 (‖y a‖ ^ 2)) := by
  intro y
  have hc : Continuous y := by unfold y; fun_prop
  have hi := m.tight.memLp hc 2
  constructor
  · refine (tendsto_zoom (p := id) (hi.integrable (by norm_num)) hc.continuousAt E hE hp).congr
      (fun i => ?_)
    dsimp [y]
    rw [← m.charge x (he i), inv_smul_smul₀ (hp i).ne']
  · refine (tendsto_zoom (p := id) (integrable_sq hi)
      (hc.norm.pow 2).continuousAt E hE hp).congr (fun i => ?_)
    dsimp [y]
    rw [← m.price x (he i), inv_mul_cancel_left₀ (hp i).ne']


theorem focus [Division.Laws] [Concentration] (W) :
    Tendsto (fun i => spread (sl (E i) W)) atBot (𝓝 0) := by
  have hi i := m.paints.slice_horizontal m.full m.valid (he i) (hp i)
  suffices Tendsto (fun i => 1 * spread (sl (E i) W)) atBot (𝓝 0) by simpa
  apply Concentration.tendsto_spread (fun _ => s)
  · exact Eventually.of_forall fun _ => ⟨m.valid, hi _, zero_le_one⟩
  · refine tendsto_const_nhds.congr fun i => ?_
    rw [spread_neutral (slice_neutral m.neutral _ (E i)), mul_zero]
  · intro _ _
    simp only [one_mul]
    refine extend_bounds m.valid _ hi ?_ _
    intro x _
    obtain ⟨hx,hg⟩ := m.focus_row E he hp hE x
    exact ⟨hg.isBoundedUnder_le, by simpa using hg.sub (hx.norm.pow 2)⟩

end Model

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

