module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sway

/-! Scaling and universal cell. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped NNReal
set_option autoImplicit false

variable [Degree.EnergyAPI.{0}]
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {D : Degree L} {x y : L} {t r b e : ℝ}


lemma RMS.scale (h : RMS D t r b e) (c : ℝ≥0) :
    RMS (c • D) (c*t) r (c*b) ((c:ℝ)^2*e) := by
  have ht : (c • D).total = c*D.total := by
    rw [← EReal.coe_eq_coe_iff,Degree.coe_total,EReal.coe_mul,Degree.coe_total]; rfl
  refine ⟨?_,h.mass,by rw [ht,← h.bias]; ring,?_⟩
  · rw [← Degree.energy_ne_top,D.ef.energy_smul]
    exact ENNReal.mul_ne_top (by simp) (D.energy_ne_top.mpr h.finite)
  · rw [ht,D.ef.energy_smul,← h.error,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.coe_toReal]
    ring


lemma Sway.scale (h : Sway D x y t r b e) (c : ℝ≥0) :
    Sway (c • D) x y (c*t) r (c*b) ((c:ℝ)^2*e) := by
  obtain ⟨l,hx,hy,m⟩ := h
  have ok {z} (hz : D z ≠ ⊥) : (c • D) z ≠ ⊥ := by
    rw [Degree.smul_apply,← D.coe_of_ne_bot hz,← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  refine ⟨l,ok hx,ok hy,?_⟩
  convert m.scale c using 1
  ext z
  rw [Degree.slice_apply,Degree.smul_apply,Degree.smul_apply,Degree.smul_apply,
    Degree.slice_apply,EReal.mul_sub_of_nonneg_of_ne_top (by simp) (by simp)]

lemma RMS.sway (h : RMS D t r b e) : Sway D ⊥ ⊤ t r b e := by
  have he := D.ef.sliceEnergy_univ
  rw [D.sliceEnergy_eq _ D.bot_ne_bot D.top_ne_bot,
    D.slice'_eq _ D.bot_ne_bot D.top_ne_bot] at he
  refine ⟨bot_le,D.bot_ne_bot,D.top_ne_bot,⟨?_,?_,?_,?_⟩⟩
  · rw [← Degree.energy_lt_top,he,Degree.energy_lt_top]; exact h.finite
  · simpa [RankIcc.rk_eq] using h.mass
  · simpa [Degree.total_slice] using! h.bias
  · rw [he]; simpa [Degree.total_slice] using! h.error


variable {M N : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] [CutOK N]

structure Duet (P : IndepPair L M N) (D : Degree L) (E : Degree M) (H : Degree N) : Prop where
  sway {x y u v t r b e s r' b' e'} :
    Sway D x y t r b e → Sway E u v s r' b' e' →
    Sway H (P.rect y u ⊔ P.left x) (P.rect y v ⊔ P.left x)
      (t+s) (r*r') (b*r' + r*b') (e*r' + r*e' + 2*b*b')

variable {P : IndepPair L M N} {E : Degree M} {H : Degree N}

omit [Degree.EnergyAPI] in
lemma Duet.reverse [SwayLaw] (h : P.Reverse D E H) : Duet P D E H :=
  ⟨SwayLaw.tensor h⟩

lemma Duet.scale (hp : Duet P D E H) {c : ℝ≥0} (hc : c ≠ 0) :
    Duet P (c • D) (c • E) (c • H) := by
  constructor; intro x y u v t r b e s r' b' e' h k
  have a := h.scale c⁻¹
  have g := k.scale c⁻¹
  rw [← mul_smul,inv_mul_cancel₀ hc,one_smul, NNReal.coe_inv] at a g
  have : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  convert (hp.sway a g).scale c using 1 <;> field_simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
