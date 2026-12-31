module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Stamp
public import OAI.NumberTheory.Langlands.Tensor.ScoreBudgetAPI.Budget
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.Tariff.Vec

/-!
# The scored budget for stamped sheets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Analysis.Langlands

open Tensor MeasureTheory _root_.NumberField

variable {E : Type} [Field E] [NumberField E]

def roof (E : Type) [Field E] [NumberField E] : RingSeminorm (𝓞 E) where
  toFun x := ⨆ σ : E →+* ℂ, ‖σ x‖
  map_zero' := by simp
  neg' := by simp
  add_le' x y := ciSup_le fun σ => by
    simp only [map_add]
    exact (norm_add_le ..).trans
      (add_le_add (Finite.le_ciSup (fun σ : E →+* ℂ => ‖σ x‖) _)
        (Finite.le_ciSup (fun σ : E →+* ℂ => ‖σ y‖) _))
  mul_le' x y := ciSup_le fun σ => by
    simp only [map_mul]
    have hx := Finite.le_ciSup (fun σ : E →+* ℂ => ‖σ x‖) σ
    have hy := Finite.le_ciSup (fun σ : E →+* ℂ => ‖σ y‖) σ
    exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

lemma roof_le {x : 𝓞 E} {c} (h : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ c) :
    roof E x ≤ c := ciSup_le h

lemma le_roof (x : 𝓞 E) (σ : E →+* ℂ) :
    ‖σ x‖ ≤ roof E x :=
  Finite.le_ciSup (fun σ : E →+* ℂ => ‖σ x‖) _

lemma roof_one : roof E 1 ≤ 1 := roof_le (by simp)

/-- Restrict an embedding to the integers. -/
def inside {L : Type} [CommRing L] (f : E →+* L) : 𝓞 E →+* L :=
  f.comp (algebraMap (𝓞 E) E)

variable {X : Type} [PseudoMetricSpace X] {H : Price X E}

omit [NumberField E] in
lemma inside_le [ScoreAPI] [SheetAPI] {L : Type} [Field L] {f : E →+* L}
    {p : Price X L} {τ : Tariff L}
    (hH : H.MetricLaw .trivial) (hp : p.Compares H f τ)
    (hτ : τ.side = 0) (hi : ∀ x : 𝓞 E, τ.abs (f x) ≤ 1)
    (s : Sheet X (𝓞 E)) :
    p.cost (s.map (inside f)) ≤ H.cost (s.map (algebraMap (𝓞 E) E)) := by
  rw [Sheet.map, Sheet.map, hp.toLaw.sheet.cost_mk, hH.toLaw.sheet.cost_mk]
  unfold Price.total
  refine iSup_mono (fun b => iSup_mono (fun _ => wExtend_mono ?_))
  let e := Function.Embedding.subtype (· ∈ b)
  refine hp.toLaw.score_le_of_ring hH.toLaw (inside f) (algebraMap (𝓞 E) E)
    ?_ (s.val ∘ e) (s.shape.valid.pull e)
  intro α _ A t
  refine (hp.bound A (algebraMap (𝓞 E) E ∘ t)).trans (add_le_of_nonpos_right ?_)
  rw [τ.vec_le_nonarch hτ]
  intro i
  rw [τ.charge_le_iff, τ.size_zero]
  exact hi _

omit [PseudoMetricSpace X] in
private lemma frob {W b : ℝ} {α : Type} {s t : SFormat X α} {z : α → 𝓞 E}
    (h : Tabs (fun i => roof E (z i) * ink (W*b) s t i) 1)
    (d : Finset α) (σ : E →+* ℂ) :
    (∑ᶠ i : d, ‖σ (z i)‖ ^ 2 *
      Real.exp (2 * (t.score i - s.score i) * W / b⁻¹)) ≤ Real.exp (2 * 0) := by
  let u (i : α) := roof E (z i) * ink (W*b) s t i
  rw [mul_zero, Real.exp_zero, finsum_eq_sum_of_fintype]
  have hu (i : α) : u i ≤ 1 := by simpa using h {i}
  calc
    _ ≤ ∑ i : d, u i := Finset.sum_le_sum fun i _ => by
      let a := ‖σ (z i)‖ * ink (W*b) s t i
      have nn : 0 ≤ a := mul_nonneg (norm_nonneg _) (ink_pos ..).le
      have ha : a ≤ u i := mul_le_mul_of_nonneg_right (le_roof _ σ) (ink_pos ..).le
      rw [div_inv_eq_mul, show 2 * (t.score i - s.score i) * W * b =
        2 * (W*b * (t.score i - s.score i)) by ring,
        two_mul, Real.exp_add, ← sq, ← mul_pow]
      rw [sq]
      exact (mul_le_of_le_one_right nn (ha.trans (hu i))).trans ha
    _ = ∑ i ∈ d, u i := Finset.sum_attach ..
    _ ≤ _ := h d

lemma stamped_le [ScoreBudgetAPI] [SheetAPI]
    (hH : H.MetricLaw .trivial)
    {ι : Type} [Fintype ι] [Nonempty ι]
    {L : ι → Type} [∀ i, Field (L i)]
    {v : ι → FinPlace E} {f : ∀ i, E →+* L i} {τ : ∀ i, Tariff (L i)}
    {μ : ∀ i, ProbabilityMeasure (Price X (L i))}
    {b W : ℝ} (hb : 0 < b) (mass : ∑ i, (v i).toPlace.weight = W)
    (inj : Function.Injective v)
    (loc : ∀ i, Price.LawCompares (μ i) H (f i) (τ i))
    (bud : H.Budget (fun i => (v i).toPlace) f τ μ)
    (norm : ∀ i x, (τ i).abs (f i x) = (v i).toPlace.abv x)
    (scale : ∀ i, (τ i).scale = b⁻¹)
    {s s' : Sheet X (𝓞 E)}
    (st : Stamp (W*b) (roof E) s s' 1)
    (u : ∀ i, Price X (L i) → ℝ)
    (int : ∀ i, Integrable (u i) (μ i))
    (bound : ∀ i, ∀ᵐ p : Price X (L i) ∂(μ i).toMeasure, p.Law (τ i) ∧
      p.cost (s.map (inside (f i))) ≤ u i p) :
    H.cost (s'.map (algebraMap (𝓞 E) E)) ≤
      ↑((∑ i, (v i).toPlace.weight * ∫ p, u i p ∂(μ i)) / W) := by

  subst W
  cases st with
  | @mk α _ x y z _ fmt tabs =>
    rw [Sheet.map_mk, hH.toLaw.sheet.cost_mk, Price.total]
    refine iSup_le fun d => iSup_le fun hd => ?_
    let e := Function.Embedding.subtype (· ∈ d)
    have hx := x.valid
    rw [fmt] at hx
    let t (i : d) := algebraMap (𝓞 E) E (z i)
    have h := ScoreBudgetAPI.le hH v inj loc bud norm (inv_pos.mpr hb) scale
      (hx.pull e) (y.valid.pull e) (t := t)
      (fun w i => w.abv_int_le_one _) (frob tabs d) u int
    simp only [mul_zero, add_zero] at h
    rw [← wExtend_coe, wExtend_le]
    refine h (fun i => ?_)
    filter_upwards [bound i] with p hp
    obtain ⟨hp,bp⟩ := hp
    rw [Sheet.map_mk, hp.sheet.cost_mk, Price.total, iSup_le_iff] at bp
    have hd' : x.fmt.IsBox ↑d := fmt.symm ▸ hd
    specialize bp d
    rw [iSup_le_iff] at bp
    specialize bp hd'
    rw [fmt, ← wExtend_coe, wExtend_le] at bp
    exact bp

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
