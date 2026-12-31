module

public import OAI.NumberTheory.Langlands.Search.Compartment
public import OAI.NumberTheory.Langlands.Route
import OAI.NumberTheory.Langlands.Search.Wall
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Search.RouteFacts
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.Lovasz

/-!
# Gaussian threshold pricing of proxies
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search
open ProbabilityTheory Real

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]

@[expose] public def ThresholdRule : Prop :=
  ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
  {Λ : ℝ} {D : Degree L} {E : Degree S} {H : Score L → Score S},
  BasicCompartment Λ D E H → ∀ {f}, Score.Bounded f → ∀ s,
  ↑(den L * Λ ^ 2) * E ((H f).ge s) =
    ↑(gaussianPDFReal 0 (f.pair f / (den L * Λ ^ 2)).toNNReal s) * D.lovasz f

lemma billing {m a Λ : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hl : 0 < Λ) (c s : ℝ) :
    gaussianPDFReal 0 1 (s * Λ / √(a/m)) * c / (√(a/m) * Λ) =
    (m*Λ^2)⁻¹ * (gaussianPDFReal 0 (a/(m*Λ^2)).toNNReal s * (m*c)) := by
  rcases ha.eq_or_lt with e|hp
  · simp [← e]
  let k := √(a/m)/Λ
  have hk : 0 < k := by unfold k; positivity
  have hv : NNReal.mk _ (sq_nonneg k) = (a/(m*Λ^2)).toNNReal := by
    ext
    change k^2 = _
    rw [coe_toNNReal _ (by positivity)]
    unfold k
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  have he : s * Λ / √(a/m) = k⁻¹ * s := by unfold k; field_simp
  rw [he,gaussianPDFReal_inv_mul hk.ne',abs_of_pos hk,mul_zero,mul_one,hv]
  unfold k
  field_simp

variable {Λ : ℝ} {D : Degree L} {E : Degree S} {H : Score L → Score S}
    {f : Score L} {c : ℝ}

public lemma BasicCompartment.fare (h : BasicCompartment Λ D E H) (r : ThresholdRule)
    (hf : f.Bounded) (hd : -D.lovasz f ≤ ↑(den L * c)) :
    Budgeted H (fun u => -E u) Λ f c := by
  intro s
  have hk := mul_pos h.den_pos (sq_pos_of_pos h.pos)
  rw [rms,billing h.den_pos f.pair_self_nonneg h.pos, EReal.coe_mul, EReal.coe_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (EReal.coe_nonneg.mpr (gaussianPDFReal_nonneg ..))) (EReal.coe_nonneg.mpr (inv_nonneg.mpr hk.le)))
  rw [mul_neg, ← r h hf, ← mul_neg, ← mul_assoc, ← EReal.coe_mul,
    inv_mul_cancel₀ hk.ne', EReal.coe_one, one_mul]

public theorem paid_proxy {ε : ℝ} {g n : ℕ}
    (hd : 0 < den L) (hf : f.InRange 0 1)
    (hε : ε < den L * ((T g n : ℝ)⁻¹)^10)
    (hi : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ U, rdist (f.ge t) U ≤ ε ∧ -D U ≤ ↑((1-t) * c)) :
    ∃ x, Proxy g n f x ∧ x.Bounded ∧ -D.lovasz x ≤ ↑(c/2) := by
  have ht := T_pos g n
  obtain ⟨_,he,-⟩ := hi (1/2) (by norm_num)
  refine Exists.imp ?_ (Wall.approximate
    (P := fun t x => ↑(-(1-t) * c) ≤ D.lovasz x) hf ?_ ?_ (sqrt_lt_sqrt ((rdist_nonneg ..).trans he) hε))
  · rintro x ⟨hx,hc,h⟩
    refine ⟨⟨hx.bounded.l2,(sq_le_sq₀ (Score.d2_nonneg ..) (sqrt_nonneg _)).mpr h.le |>.trans
      (sq_sqrt (by positivity)).le⟩,hx.bounded, EReal.neg_le.mpr ?_⟩
    rw [← EReal.coe_neg,show -(c/2) = -(1-1/2) * c by ring]
    exact hc
  · intro a b x y hx hy h1 h2
    refine le_trans ?_ (D.lovasz_superadd (hx.bounded.scale _) (hy.bounded.scale _))
    rw [D.lovasz_scale _ (by norm_num), D.lovasz_scale _ (by norm_num)]
    have hp : 0 ≤ (↑(1/2:ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 hp)
      (mul_le_mul_of_nonneg_left h2 hp))
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)
  · intro t ht
    obtain ⟨U,hU,hc⟩ := hi t ht
    exact ⟨U,hU,by rw [D.lovasz_ind, neg_mul,EReal.coe_neg]; exact EReal.neg_le.mpr hc⟩

public lemma BasicCompartment.mobile {x : Score L} {g n : ℕ}
    (h : BasicCompartment Λ D E H) (r : ThresholdRule)
    (hx : Proxy g n f x) (hb : x.Bounded) (hd : -D.lovasz x ≤ ↑c) :
    ∃ M, Moves H (fun u => -E u) g n M f := by
  let w := max c 0 / den L
  have hp := h.den_pos
  have hw : 0 ≤ w := by unfold w; positivity
  refine ⟨w / (rms x * Λ) / tailBase g n ^ 2,x,hx,?_⟩
  rw [div_mul_cancel₀ _ (by unfold tailBase; positivity)]
  refine (h.fare r hb ?_).cheap h.pos.le hw
  rw [mul_div_cancel₀ _ hp.ne']
  exact hd.trans (EReal.coe_le_coe (le_max_left ..))

end OAI.NumberTheory.Langlands.Search
