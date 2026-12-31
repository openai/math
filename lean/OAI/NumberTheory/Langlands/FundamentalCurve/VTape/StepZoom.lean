module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Trail
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeScale

/-! Zooming a manifest. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open Analysis.Langlands

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical
variable [Fintype ι] {i : ι} {A B : ι → LProfile G} {F F' : LProfile G}
variable {u δ : ℝ} {b : Batch ℝ}

section
variable {n : ℕ}
omit [Fintype ι]

lemma herm_block {alg : StarSubalgebra ℝ (Mat n)} {D : Sq n ι} (hd : Herm alg D) :
    Herm alg (block κ D) := hd.attach Over.zero Herm.zero

lemma col_extend {alg : StarSubalgebra ℝ (Mat n)} {x : ι → Mat n} (hx : Column alg x) :
    Column alg (extend κ x)
  | .inl j => hx j
  | .inr _ => alg.zero_mem

private lemma smul_aug (a : ℝ) (D : Sq n ι) (x : ι → Mat n) (τ ε : ℝ) :
    ε • augment a D x τ = augment a (ε • D) (ε • x) (ε*τ) := by
  ext (_|_) (_|_) : 2 <;>
    simp [augment, MatrixVolume.attach, diagVal,mul_div_assoc,mul_smul]

end

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] in
private lemma resonant (p : TimeMode G) : ∃ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ z, scale z = ε^2 ∧ p.S z = ε • 1 := by
  let e := fun y => Real.sqrt (Real.exp (-y))
  have he : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.sqrt,
       .of_forall (fun _ => Real.sqrt_pos.mpr (Real.exp_pos _))⟩
  refine he.frequently ((frequently_timeChar_eq_one p.2).mono fun y hy => ?_)
  let z : TimeGroup G := (.ofAdd (-y), 1)
  have hc : timeChar (-p.2) z.1 = 1 := by
    simpa [z,timeChar_apply] using hy
  have hr : p.ρ z = 1 := by simp [p.ρ_apply,hc,show z.2 = 1 from rfl]
  exact ⟨z,(Real.sq_sqrt (Real.exp_pos _).le).symm, by rw [p.S_apply,hr]; rfl⟩

omit [Fintype ι] in
private lemma width_mul {n : ℕ} (a ε : ℝ) (D : Sq n ι) (j : ι) :
    width a (ε • D) j = ε * width a D j := by
  rw [width,width,Matrix.smul_apply,theta_smul,mul_left_comm]

omit [T2Space G] [SecondCountableTopology G] in
private lemma zoom_error {n : ℕ} {a ε : ℝ} (he : 0 < ε)
    (he' : ε * ∑ j, (A j).mass ≤ 1)
    {D : Sq n ι} (hi : 0 ≤ width a D i) :
    ε ^ Fintype.card ι * errorProduct i A (width a D) ≤
      ε * Real.exp 2 * envelope a (ε • D) := by
  have card : Fintype.card ι = (univ.erase i).card + 1 := by
    rw [← card_insert_of_notMem (notMem_erase i univ), insert_erase (mem_univ i), card_univ]
  rw [card,pow_succ',mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he.le
  unfold errorProduct
  rw [← prod_const, ← prod_mul_distrib]
  calc
    _ ≤ ∏ j ∈ univ.erase i, Real.exp (ε * plus A (width a D) j - 1) := by
      apply prod_le_prod₀ (fun _ _ => mul_nonneg he.le (le_max_right ..))
      intro j _
      rcases max_choice (plus A (width a D) j) 0 with h|h <;> rw [h]
      · linarith [Real.add_one_le_exp (ε * plus A (width a D) j - 1)]
      · simp only [mul_zero]; positivity
    _ ≤ _ := by
      rw [← Real.exp_sum, envelope, ← Real.exp_add, Real.exp_le_exp]
      rw [sum_erase_eq_sub (h := mem_univ i)]
      simp only [plus,width_mul,mul_add, sum_sub_distrib,sum_add_distrib, ← mul_sum]
      linarith [mul_nonneg he.le hi,mul_nonneg he.le (A i).mass_nonneg]

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable [ChargeTensorAPI]
variable {D E : Sq p.dim ι}
variable {x y : ι → Mat p.dim} {τ υ q r : ℝ}
variable {β : Batch (Sq p.dim ι)} {H : Sq p.dim ι} {ε : ℝ}

private lemma zoom_probe
    (hx : Column p.alg x) (hD : Herm p.alg D) (τ : ℝ)
    (he : 0 < ε) (hs : ∃ z, scale z = ε^2 ∧ p.S z = ε • 1) :
    ε ^ Fintype.card ι * h.V.v (augment a D x τ) =
      ε * h.V.v (augment a (ε • D) x (τ/ε)) := by
  obtain ⟨z,hz,hS⟩ := hs
  have hc : (fun i => x i * p.S z) = ε • x := by funext; simp [hS]
  have ht : ε^2 * (τ/ε) = ε*τ := by field_simp
  have e := h.V_probe_right (hD.smul ε) x hx (τ/ε) z
  rw [hz,hc,ht, ← smul_aug,h.homogeneous (hD.augment hx ..) he,
    Fintype.card_sum,Fintype.card_unit,pow_succ',mul_assoc, sq, mul_assoc] at e
  exact mul_left_cancel₀ he.ne' e

private lemma zero_aug (hx : Column p.alg x) (hD : Herm p.alg D) (τ : ℝ)
    {j : ι} (hj : width a D j ≤ 0) :
    h.V.v (augment a D x τ) = 0 := by
  obtain ⟨l,u⟩ := h.range (hD.augment hx a τ)
  refine le_antisymm (u.trans_eq (prod_eq_zero (mem_univ (.inl j)) ?_)) l
  rw [h.probe_width,Sum.elim_inl,max_eq_right hj]

private lemma zoom_bound {α : Type} [Fintype α] {w : α → ℝ} {J : α → Sq p.dim ι}
    (hx : Column p.alg x) (hy : Column p.alg y)
    (hw : ∀ j, 0 ≤ w j) (hH : Herm p.alg H) (hJ : ∀ j, Herm p.alg (J j))
    (he : 0 < ε) (hs : ∃ z, scale z = ε^2 ∧ p.S z = ε • 1)
    (he' : ε * ∑ j, (A j).mass ≤ 1)
    (hq : 0 ≤ q) (hr : q * Real.exp 2 ≤ r)
    (hb : ∀ D : Sq p.dim ι, Herm p.alg D → (∀ j, 0 ≤ width a D j) →
      h.V.v (augment a D x τ) ≤ h.V.v (augment a (D + H) y υ) +
        ∑ j, w j * h.V.v (D + J j) + q * errorProduct i A (width a D))
    (hE : Herm p.alg E) :
    ε * h.V.v (augment a E x (τ/ε)) ≤
      ε * h.V.v (augment a (E + ε • H) y (υ/ε)) +
        ∑ j, w j * h.V.v (E + ε • J j) + ε * r * envelope a E := by
  obtain ⟨D,hD,rfl⟩ : ∃ D, Herm p.alg D ∧ E = ε • D :=
    ⟨_,hE.smul ε⁻¹,(smul_inv_smul₀ he.ne' E).symm⟩
  rw [← h.zoom_probe hx hD τ he hs, ← smul_add, ← h.zoom_probe hy (hD.add hH) υ he hs]
  by_cases hk : ∀ j, 0 ≤ width a D j
  · refine (mul_le_mul_of_nonneg_left (hb D hD hk) (by positivity)).trans ?_
    rw [mul_add,mul_add,Finset.mul_sum]
    refine add_le_add (add_le_add le_rfl (sum_congr rfl ?_).le) ?_
    · intro j _
      rw [← smul_add,h.homogeneous (hD.add (hJ j)) he,mul_left_comm]
    · rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (zoom_error he he' (hk i)) hq).trans ?_
      rw [← mul_assoc,mul_left_comm q]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr he.le) (Real.exp_pos _).le
  · push Not at hk
    obtain ⟨j,hj⟩ := hk
    rw [h.zero_aug hx hD τ hj.le,mul_zero]
    have hr' := (mul_nonneg hq (Real.exp_pos _).le).trans hr
    exact add_nonneg (add_nonneg
      (mul_nonneg (by positivity) (h.range ((hD.add hH).augment hy ..)).1)
      (sum_nonneg fun j _ => mul_nonneg (hw j) (h.range (hE.add ((hJ j).smul ε))).1))
      (mul_nonneg (mul_nonneg he.le hr') (Real.exp_pos _).le)

lemma step_of_zoom {α : Type} [Fintype α] {w : α → ℝ} {J : α → Sq p.dim ι}
    (hx : Column p.alg x) (hy : Column p.alg y)
    (hw : ∀ j, 0 ≤ w j) (hH : Herm p.alg H) (hJ : ∀ j, Herm p.alg (J j))
    (hτ : 0 < τ) (hυ : 0 < υ) (hm : υ + ∑ j, w j = τ)
    (hd : ∃ E, Herm p.alg E ∧ ‖E‖ ≤ r ∧
      Same (υ • H + ∑ j, w j • J j) (sqr y - sqr x + E))
    (hq : 0 ≤ q) (hr : q * Real.exp 2 ≤ r)
    (hb : ∀ {κ : Type} [Fintype κ] (D : Sq p.dim (ι ⊕ κ)), Herm p.alg D →
      (∀ j, 0 ≤ width a D j) →
      h.V.v (augment a D (extend κ x) τ) ≤
        h.V.v (augment a (D + block κ H) (extend κ y) υ) +
        ∑ j, w j * h.V.v (D + block κ (J j)) +
          q * errorProduct (.inl i) (extend κ A) (width a D)) :
    Nonempty (Step p.alg a h.V x y r) := by
  let e := (Fintype.equivFin α).symm
  refine ⟨⟨τ,υ,hτ,hυ,_,fun j => w (e j),H,fun j => J (e j),?_,
    hH,fun _ => hJ _,?_,?_⟩⟩
  · rwa [e.sum_comp w]
  · rwa [e.sum_comp (fun j => w j • J j)]
  · have ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε * ∑ j, (A j).mass ≤ 1 :=
      Eventually.and self_mem_nhdsWithin <| (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.mul_const _)).eventually (ge_mem_nhds (by simp))
    refine ((resonant p).and_eventually ha).mono ?_
    rintro ε ⟨hs,he,he'⟩ κ _ D hD
    rw [e.sum_comp (fun j => w j * h.V.v (D + ε • MatrixVolume.attach (J j) 0 0))]
    refine h.zoom_bound (col_extend hx) (col_extend hy) hw (herm_block hH)
      (fun j => herm_block (hJ j)) he hs ?_ hq hr hb hD
    simpa [Fintype.sum_sum_type,extend] using he'

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
