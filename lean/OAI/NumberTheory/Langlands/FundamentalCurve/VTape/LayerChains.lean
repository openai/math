module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.LensNull

/-! Finite chains from local increments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx Arith
open scoped Analysis.Langlands.Frobenius

/-- Rational at all sufficiently large widths. -/
def Tall (t : VTape R G) (F : LProfile G) :=
  ∀ᶠ u in atTop, (t.k.T u).Rational (t.kernel u F)

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable {F F' : LProfile G}

lemma tall (hf : W F) : t.Tall F :=
  (eventually_gt_atTop _).mono (fun _ => h.rational_kernel hf)

lemma tall_sup (hf : t.Tall F) (hf' : t.Tall F') : t.Tall (F ⊔ F') := by
  filter_upwards [hf,hf',eventually_ge_atTop 0] with u hu hu' hu₀
  rw [t.kernel_sup h.ranks hu₀]
  exact hu.inf hu'

lemma tall_inf (hf : t.Tall F) (hf' : t.Tall F') : t.Tall (F ⊓ F') := by
  filter_upwards [hf,hf',eventually_ge_atTop (F ⊔ F').mass] with u hu hu' hm
  rw [t.kernel_inf h.ranks ((F ⊔ F').mass_nonneg.trans hm) _ _ hm]
  exact hu.sup hu'

open scoped NNReal

lemma tall_smul {f : Profile G} (hf : LowerSemicontinuous f)
    (hfin : ∀ u, t.k.height u f ≠ ⊤) (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    t.Tall (s • LProfile.ofProfile f hf) := by
  have hl : LowerSemicontinuous (s • f : Profile G) :=
    (s • LProfile.ofProfile f hf).lower
  filter_upwards [eventually_ge_atTop 0] with u hu
  have he : s • LProfile.ofProfile f hf = LProfile.ofProfile (s • f) hl := by ext; rfl
  rw [he,t.kernel_ofProfile h.ranks hu, h.ranks.rational_iff hu]
  rw [← mul_div_cancel₀ u hs.ne', h.regular.height_smul hf]
  exact ENNReal.mul_ne_top (by finiteness) (hfin _)

lemma bump {y : TimeGroup G} {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 y)
    {η : ℝ} (he : 0 < η) :
    ∃ P : LProfile G, P.Tiny U η ∧ 0 < P y ∧
      ∀ n : ℕ, t.Tall ((n : ℝ≥0) • P) := by
  have hc : Continuous (fun z : TimeGroup G × TimeGroup G => z.1 * (z.2⁻¹ * y)) :=
    by fun_prop
  obtain ⟨V,hV,S,hS,hvs⟩ := mem_nhds_prod_iff.mp ((hc.tendsto (1,1))
    (show U ∈ 𝓝 (1 * (_⁻¹ * y)) by simpa))
  have : (t.k.focusing 1 1).NeBot := KernelSource.CanFocus.neBot h.canFocus zero_lt_one 1
  have ha := t.k.aims_focusing 1 1
  obtain ⟨f,hf,hm,ht⟩ := ((ha (V ∩ S) (inter_mem hV hS) η he).and
    ((ha.mass_lt tendsto_const_nhds zero_lt_one).and ha.height_ne_top)).exists
  simp only [id_eq] at hf hm ht
  obtain ⟨x,hx⟩ : ∃ x, 0 < f x := by
    by_contra! H
    apply hf.mass_pos.not_ge
    exact MeasureTheory.integral_nonpos H
  let z := x⁻¹ * y
  have hl : LowerSemicontinuous (f.right z) :=
    hf.lsc.comp (continuous_id.mul continuous_const)
  refine ⟨LProfile.ofProfile _ hl, ?_, ?_, ?_⟩
  · intro a ha
    change 0 < f (a * z⁻¹) at ha
    have : a * z⁻¹ * z ∈ U :=
      hvs (show (a * z⁻¹,x) ∈ V ×ˢ S from
        ⟨(hf.support ha.ne').1,(hf.support hx.ne').2⟩)
    exact ⟨by simpa using this,hf.le _⟩
  · change 0 < f (y * z⁻¹)
    simpa [z]
  · rintro (_|n)
    · simpa using h.tall h.zero
    · apply h.tall_smul hl _ _ (by positivity)
      intro u
      rw [h.regular.height_right]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.regular.finite hf.lsc hm ht u)

/-- A transitive relation supporting small local increments can connect
arbitrary tall endpoints up to equality on a prescribed compact set. -/
lemma chain (M : LProfile G → LProfile G → Prop)
    (trans : ∀ {P Q Z}, M P Q → M Q Z → M P Z)
    (loc : ∀ y : TimeGroup G, ∃ U ∈ 𝓝 y, ∃ η : ℝ, 0 < η ∧
      ∀ P Q : LProfile G, t.Tall P → t.Tall Q → P ≤ Q →
      ∀ Z : LProfile G, Z.Tiny U η → Q ≤ P + Z → M P Q)
    {K : Set (TimeGroup G)} (hk : IsCompact K)
    (hf' : t.Tall F') :
    ∀ F : LProfile G, t.Tall F → F ≤ F' →
      ∃ Q, M F Q ∧ F ≤ Q ∧ Q ≤ F' ∧ t.Tall Q ∧ Set.EqOn Q.toFun F' K := by
  have refl (P : LProfile G) (hp : t.Tall P) : M P P := by
    obtain ⟨_,_,_,_,hl⟩ := loc 1
    exact hl _ _ hp hp le_rfl 0 (fun x hx => (lt_irrefl (0:ℝ) hx).elim) (by simp)
  let goal (K : Set (TimeGroup G)) := ∀ F : LProfile G, t.Tall F → F ≤ F' →
      ∃ Q, M F Q ∧ F ≤ Q ∧ Q ≤ F' ∧ t.Tall Q ∧ Set.EqOn Q.toFun F' K
  refine hk.induction_on (p := goal) ?_ ?_ ?_ ?_
  · exact fun F hf he => ⟨F,refl _ hf,le_rfl,he,hf,by simp⟩
  · intro _ _ hle ih F hf he
    obtain ⟨Q,h₁,h₂,h₃,h₄,h₅⟩ := ih F hf he
    exact ⟨Q,h₁,h₂,h₃,h₄,h₅.mono hle⟩
  · intro _ _ ih jh F hf he
    obtain ⟨Q,h₁,h₂,h₃,h₄,h₅⟩ := ih F hf he
    obtain ⟨P,h₁',h₂',h₃',h₄',h₅'⟩ := jh Q h₄ h₃
    exact ⟨P,trans h₁ h₁',h₂.trans h₂',h₃',h₄',
      fun y hy => hy.elim (fun h => (h₃' y).antisymm ((h₅ h).ge.trans (h₂' y))) (fun h => h₅' h)⟩
  · intro y _
    obtain ⟨U,hU,η,he,hl⟩ := loc y
    obtain ⟨Z,hz,hpos,hT⟩ := h.bump hU he
    obtain ⟨c,hc⟩ := F'.bounded
    let P (n : ℕ) := (n : ℝ≥0) • Z
    obtain ⟨n,hn⟩ := exists_nat_gt (c / Z y)
    have hc' : c < P n y := by simpa [P] using (div_lt_iff₀ hpos).mp hn
    refine ⟨{x | c < P n x},mem_nhdsWithin_of_mem_nhds ((P n).lower y _ hc'),?_⟩
    intro F hf hle
    let Q (m : ℕ) := F' ⊓ (F ⊔ P m)
    have hq (m) : t.Tall (Q m) := h.tall_inf hf' (h.tall_sup hf (hT m))
    refine ⟨Q n, ?_,le_inf hle le_sup_left, inf_le_left, hq _, ?_⟩
    · suffices ∀ m, M F (Q m) from this n
      intro m
      induction m with
      | zero =>
        have : P 0 ≤ F := by simp [P]; exact fun x => F.nonneg x
        rw [show Q 0 = F by unfold Q; rw [sup_eq_left.mpr this, inf_eq_right.mpr hle]]
        exact refl _ hf
      | succ m ih =>
        have hstep (x) : P (m+1) x = P m x + Z x := by simp [P,add_mul]
        have hm : Q m ≤ Q (m+1) :=
          inf_le_inf le_rfl (sup_le_sup le_rfl
            (fun x => by rw [hstep]; exact le_add_of_nonneg_right (Z.nonneg x)))
        refine trans ih (hl _ _ (hq _) (hq _) hm Z hz ?_)
        intro x
        change min (F' x) (max (F x) (P (m+1) x)) ≤ min (F' x) (max (F x) (P m x)) + Z x
        rw [hstep, ← min_add_add_right, ← max_add_add_right]
        have := Z.nonneg x
        gcongr <;> linarith
    · intro x hx
      change min (F' x) (max (F x) (P n x)) = F' x
      rw [min_eq_left ((hc x).trans ((show c < P n x from hx).le.trans (le_max_right ..)))]

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
