module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SwayScale

/-! Collections of cells with centered overall strike, bounded cost. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped NNReal
set_option autoImplicit false

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {D : Degree L} {x y : L} {t r b e : ℝ}

variable {I : Type} [Fintype I]

/-- Collect intervals with given local strikes.
Rank sums to the whole mass; biases sum to zero;
mean square error bounded by w. -/
def Bill (D : Degree L) (A B : I → L) (t : I → ℝ) (w : ℝ) :=
  ∃ r b e : I → ℝ, (∑ i, r i) = rk (⊤ : L) ∧ (∑ i, b i) = 0 ∧
    (∑ i, e i) ≤ rk (⊤ : L) * w ∧
    ∀ i, Sway D (A i) (B i) (t i) (r i) (b i) (e i)

lemma Bill.flag {n} {F : FlagChain L n} {t w} {r b e : Fin n → ℝ}
    (h : ∀ i, Sway D (F.lo i) (F.hi i) (t i) (r i) (b i) (e i))
    (hc : (∑ i, F.mass i * t i) = D.total)
    (he : (∑ i, e i) ≤ rk (⊤ : L) * w) :
    Bill D F.lo F.hi t w := by
  have m i : F.mass i = r i := (h i).mass
  refine ⟨r,b,e,by simp only [← m,F.sum_mass],?_,he,h⟩
  simp only [← (h _).bias, Finset.sum_sub_distrib, ← m,mul_comm (t _),hc]
  apply sub_eq_zero.mpr
  simpa [Degree.total] using F.sum_sub (fun z => (D z).toReal)

namespace Bill

lemma single (h : Sway D ⊥ ⊤ t r 0 e) {w} (he : e ≤ r * w) :
    Bill D (fun _ : Unit => ⊥) (fun _ => ⊤) (fun _ => t) w := by
  have m : r = rk (⊤ : L) := by simp [← h.mass]
  exact ⟨fun _ => r,fun _ => 0,fun _ => e,by simp [m],by simp,by simpa [← m],fun _ => h⟩

variable {A B : I → L} {t : I → ℝ} {w : ℝ}

lemma mono (h : Bill D A B t w) {v} (hle : w ≤ v) : Bill D A B t v :=
  let ⟨_,_,_,hr,hb,he,m⟩ := h
  ⟨_,_,_,hr,hb,he.trans (mul_le_mul_of_nonneg_left hle (rk_nonneg _)),m⟩

lemma scale [Degree.EnergyAPI.{0}] (h : Bill D A B t w) (c : ℝ≥0) :
    Bill (c • D) A B (fun i => c*t i) ((c:ℝ)^2*w) := by
  obtain ⟨r,b,e,hr,hb,he,m⟩ := h
  refine ⟨r,fun i => c*b i,fun i => (c:ℝ)^2*e i,hr,by rw [← Finset.mul_sum,hb,mul_zero],
    ?_,fun i => (m i).scale c⟩
  rw [← Finset.mul_sum,mul_left_comm (rk _)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

variable {K : Type} [Fintype K]

lemma equiv (h : Bill D A B t w) (f : K ≃ I) :
    Bill D (A ∘ f) (B ∘ f) (t ∘ f) w := by
  obtain ⟨r,b,e,hr,hb,he,m⟩ := h
  exact ⟨_,_,_,(f.sum_comp r).trans hr,(f.sum_comp b).trans hb,
    (f.sum_comp e).trans_le he,fun _ => m _⟩

variable {M N : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] [CutOK N]
    {P : IndepPair L M N} {E : Degree M} {H : Degree N}
    {J : I → Type} [∀ i, Fintype (J i)]

lemma graft {U V : ∀ i, J i → M} {s : ∀ i, J i → ℝ} {v : I → ℝ}
    (hp : Duet P D E H) (h : Bill D A B t w)
    (k : ∀ i, Bill E (U i) (V i) (s i) (v i)) {c}
    (hc : ∀ (r : I → ℝ), (∑ i, r i) = rk (⊤ : L) →
      (∀ i, rk (B i) - rk (A i) = r i) →
      (∑ i, r i * v i) = rk (⊤ : L) * c) :
    Bill H
      (fun i : Sigma J => P.rect (B i.1) (U i.1 i.2) ⊔ P.left (A i.1))
      (fun i => P.rect (B i.1) (V i.1 i.2) ⊔ P.left (A i.1))
      (fun i => t i.1 + s i.1 i.2) (w+c) := by
  obtain ⟨r,b,e,hr,hb,he,m⟩ := h
  choose u a d hu ha hd n using k
  refine ⟨_,_,_,?_,?_,?_,fun i => hp.sway (m i.1) (n i.1 i.2)⟩
  · simp [Fintype.sum_sigma,← Finset.mul_sum,← Finset.sum_mul,hu,hr,P.rk_top]
  · simp [Fintype.sum_sigma,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      ha,hb,hu]
  · simp only [Fintype.sum_sigma,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      ha,hu,mul_zero,Finset.sum_const_zero,add_zero]
    refine (add_le_add (mul_le_mul_of_nonneg_right he (rk_nonneg _))
      (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (m i).rank_nonneg))).trans ?_
    simp only [mul_left_comm _ (rk (⊤ : M)), ← Finset.mul_sum,hc r hr (fun i => (m i).mass),
      P.rk_top]
    exact le_of_eq (by ring)

end Bill

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
