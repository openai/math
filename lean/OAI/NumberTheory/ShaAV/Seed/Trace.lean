module

public import OAI.NumberTheory.ShaFiniteness.Green.Asum
public import OAI.NumberTheory.ShaFiniteness.Adelic.Conjugate
public import OAI.NumberTheory.ShaFiniteness.Adelic.Small
import OAI.NumberTheory.ShaFiniteness.Section.Descent
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import OAI.NumberTheory.RankCircuits.EC.World

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real Module

namespace SAV

variable {X : Type*}

/-- Pointwise adelic bound, with cost `B` at infinity. -/
def SmallW (ω : World → X → ℝ) (B : ℝ) (f : X → ℂ) : Prop :=
  ∀ w x, w.v (f x) * ω w x ≤ exp (winf B w)

namespace SmallW

variable {ω ω' : World → X → ℝ} {A B : ℝ} {f : X → ℂ}

lemma mono (h : SmallW ω A f) (hab : A ≤ B) : SmallW ω B f := by
  intro w x
  exact (h w x).trans (exp_le_exp.mpr (by cases w; exact hab; exact le_rfl))


lemma mono_weight (h : SmallW ω A f) (le : ∀ w x, ω' w x ≤ ω w x) : SmallW ω' A f := by
  intro w x
  exact le_trans (mul_le_mul_of_nonneg_left (le w x) (w.v.nonneg _)) (h w x)

lemma zero : SmallW ω A (0 : X → ℂ) := by
  intro w x
  rw [Pi.zero_apply, map_zero, zero_mul]
  exact (exp_pos _).le

lemma smul (h : SmallW ω B f) {a : ℂ} (ha : ∀ w : World, w.v a ≤ exp (winf A w)) :
    SmallW ω (A+B) (a • f) := by
  intro w x
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, show
     winf (A+B) w = winf A w + winf B w by cases w; rfl; exact (zero_add 0).symm, exp_add]
  exact le_trans (mul_le_mul_of_nonneg_left (h w x) (w.v.nonneg _))
    (mul_le_mul_of_nonneg_right (ha w) (exp_pos _).le)

lemma sum {ι : Type*} {s : Finset ι} {u : ι → X → ℂ}
    (h : ∀ i ∈ s, SmallW ω B (u i)) :
    SmallW ω (log (s.card : ℝ) + B) (∑ i ∈ s, u i) := by
  intro w x
  by_cases hw : 0 < ω w x
  swap
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (w.v.nonneg _) (not_lt.mp hw))
      (exp_pos _).le
  rw [Finset.sum_apply, ← le_div_iff₀ hw]
  refine (w.v_sum _ _ (div_nonneg (exp_pos _).le hw.le)
    (fun i hi => (le_div_iff₀ hw).mpr (h i hi w x))).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  cases w with
  | fin => rw [World.loss_fin, one_mul]; exact le_rfl
  | inf =>
    change s.card * exp B ≤ exp (log ↑s.card + B)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) (exp_pos _).le

lemma conj {act : AutC → X → X} {g : AutC}
    (h : SmallW ω B f)
    (hw : ∀ w x, ω (wact w g) (act g⁻¹ x) = ω w x) :
    SmallW ω B (conjFn act g f) := by
  intro w x
  rw [conjFn, ← v_wact, ← hw]
  have H : winf B w = winf B (wact w g) := by cases w <;> rfl
  rw [H]
  exact h _ _

end SmallW

namespace RelativeTrace

variable {act : AutC → X → X} {F K : Amb} [NumberField K]

private lemma conj_mul
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g*h) x = act g (act h x))
    {g h : AutC} (hg : Fixes g F) (hh : Fixes h F) (f : X → ℂ) :
    conjFn act (g*h) f = conjFn act g (conjFn act h f) := by
  funext x
  rw [conjFn, mul_inv_rev, hm _ _ hh.inv hg.inv, conjFn, conjFn]
  rfl

open Classical in
/-- Keep only conjugates fixing F; using all embeddings keeps extraction of
the identity summand identical to the absolute case. -/
private def summand (act : AutC → X → X) (F : Amb) (f : X → ℂ)
    (σ : Arch K) : X → ℂ :=
  if Fixes (archLift σ) F then conjFn act (archLift σ) f else 0

private lemma term
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g*h) x = act g (act h x))
    (le : F ≤ K) {f : X → ℂ} (hf : Covariant act K f) (g : AutC) (hg : Fixes g F)
    (σ τ : Arch K) (ht : ∀ x, τ x = g (σ x)) :
    conjFn act g (summand act F f σ) = summand act F f τ := by
  let u := (g * archLift σ)⁻¹ * archLift τ
  have hu : Fixes u K := by
    intro x hx
    have e : (g * archLift σ) x = archLift τ x := by
      change g (archLift σ x) = _
      lift x to K using hx
      rw [archLift_apply, archLift_apply]
      exact (ht x).symm
    change (g * archLift σ).symm (archLift τ x) = x
    rw [←e, RingEquiv.symm_apply_apply]
  have huF := hu.mono le
  have left : g * archLift σ * u = archLift τ := mul_inv_cancel_left ..
  have right : g⁻¹ * (archLift τ * u⁻¹) = archLift σ := by
    rw [←left, mul_inv_cancel_right, inv_mul_cancel_left]
  have iff' : Fixes (archLift τ) F ↔ Fixes (archLift σ) F :=
    ⟨fun h => right ▸ hg.inv.mul (h.mul huF.inv),
     fun h => left ▸ (hg.mul h).mul huF⟩
  unfold summand
  split
  next h =>
    rw [if_pos (iff'.mpr h), ←left, conj_mul hm (hg.mul h) huF, hf.conj hu, conj_mul hm hg h]
  next h =>
    rw [if_neg (mt iff'.mp h)]
    funext
    exact map_zero g

/-- Weighted sum of conjugates. -/
private def tr (act : AutC → X → X) (F : Amb) (f : X → ℂ) (x : K) : X → ℂ :=
  ∑ σ : Arch K, σ x • summand act F f σ

private lemma cov
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g*h) x = act g (act h x))
    (le : F ≤ K) {f : X → ℂ} (hf : Covariant act K f) (x : K) :
    Covariant act F (tr act F f x) := by
  refine covariant_iff_conj.mpr (fun g hg => ?_)
  let e : Arch K ≃ Arch K :=
    { toFun := g.toRingHom.comp
      invFun := g.symm.toRingHom.comp
      left_inv := fun _ => RingHom.ext fun _ => g.symm_apply_apply _
      right_inv := fun _ => RingHom.ext fun _ => g.apply_symm_apply _ }
  rw [tr, conjFn_sum]
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  rw [conjFn_smul, term hm le hf g hg σ (e σ) (fun _ => rfl)]
  rfl

open NumberField in
private lemma recover
    (le : F ≤ K) {f : X → ℂ} (hf : Covariant act K f)
    {S : Set K} (hS : Submodule.span ℚ S = ⊤)
    {V : Submodule ℂ (X → ℂ)}
    (h : ∀ x ∈ S, tr act F f x ∈ V) :
    f ∈ V := by
  classical
  let σ₀ : Arch K := K.val.toRingHom
  let L : (Arch K → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun a => ∑ σ, a σ • summand act F f σ
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [smul_smul,Finset.smul_sum] }
  have t : ⊤ ≤ V.comap L := by
    let W := (V.comap L).restrictScalars ℚ
    let φ := (canonicalEmbedding K).toRatAlgHom.toLinearMap
    have hw : ⊤ ≤ W.comap φ := by
      rw [← hS, Submodule.span_le]
      exact fun x hx => h x hx
    rw [← (canonicalEmbedding.latticeBasis K).span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [canonicalEmbedding.latticeBasis_apply]
    exact hw Submodule.mem_top
  have hz : summand act F f σ₀ = f := by
    have hg : Fixes (archLift σ₀) K := fun x hx => archLift_apply σ₀ ⟨x,hx⟩
    rw [summand, if_pos (hg.mono le), hf.conj hg]
  have := t (Submodule.mem_top (x := (Pi.single σ₀ 1)))
  simpa [L,Pi.single_apply,hz] using this

end RelativeTrace

open RelativeTrace

/-- Recover a section defined over K from sections defined over F, paying
the house cost of small algebraic integers spanning K over ℚ and a factor
at most the absolute degree of K. Only the conjugates of the input section
over F need satisfy the weight bounds. -/
theorem mem_span_smallW_of_conj
    {F K : Amb} [NumberField K] (le : F ≤ K)
    {act : AutC → X → X} {f : X → ℂ}
    {B H : ℝ} {ω : World → X → ℝ} {V : Submodule ℂ (X → ℂ)}
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g*h) x = act g (act h x))
    (hf : Covariant act K f)
    (hconj : ∀ g, Fixes g F → conjFn act g f ∈ V ∧ SmallW ω B (conjFn act g f))
    (hb : log (finrank ℚ K) + (adelicCost K + 1 + B) ≤ H) :
    f ∈ Submodule.span ℂ {s | s ∈ V ∧ Covariant act F s ∧ SmallW ω H s} := by
  refine recover le hf (small_span K) fun x hx => ?_
  have hs (σ : Arch K) :
      summand act F f σ ∈ V ∧ SmallW ω B (summand act F f σ) := by
    unfold summand
    split
    next h => exact hconj _ h
    next => exact ⟨V.zero_mem, SmallW.zero⟩
  refine Submodule.subset_span ⟨?_, cov hm le hf x, ?_⟩
  · exact V.sum_mem fun σ _ => V.smul_mem _ (hs σ).1
  · refine SmallW.mono (SmallW.sum (fun σ _ =>
      (hs σ).2.smul (A := adelicCost K + 1) ?_)) ?_
    · intro w
      have v := hx (place K (wact w (archLift σ)))
      rw [← archLift_apply σ]
      cases w <;> exact v
    · rwa [Finset.card_univ,NumberField.Embeddings.card]

end SAV
