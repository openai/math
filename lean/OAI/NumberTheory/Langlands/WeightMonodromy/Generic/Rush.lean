module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Pair
public import OAI.NumberTheory.Langlands.UFrame.ApproxTendsto
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Separated scales

We need

* final stage scale `T`;
* early slope size `t`, much smaller than `T`, but still≫log `T`;
* row basis precision `s`, much smaller;
* loss parameter `η` for the initial prime sampling, much smaller still.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands

open _root_.Filter Real

structure Pace where
  T : ℝ
  t : ℝ
  s : ℕ
  η : ℝ

abbrev U := UFrame.omega

structure Rush (p : ℕ → Pace) : Prop where
  T : Huge (U.cls fun i => (p i).T)
  t : Huge (U.cls fun i => (p i).t)
  s : Huge (U.cls fun i => ((p i).s : ℝ))
  η : Huge (U.cls fun i => (p i).η)
  tT : (U.cls fun i => (p i).t) ≺ₙ U.cls fun i => (p i).T
  st : (U.cls fun i => ((p i).s : ℝ)) ≺ₙ U.cls fun i => (p i).t
  ηs : (U.cls fun i => (p i).η) ≺ₙ U.cls fun i => ((p i).s : ℝ)
  logT : (U.cls fun i => log (p i).T) ≺ₙ U.cls fun i => (p i).t

variable {F : Type} [Field F] [NumberField F]

theorem rush_of_not_dyed {H : OpenSubgroup (AbsGal F)} {g : AbsGal F}
    (hf : Fires H g) {P : FinPlace F → Prop} (h : ¬ Dyed H g P) :
    ∃ p : ℕ → Pace, Rush p ∧ ∀ i b, Warm H g P (p i).T (exp (-(p i).η)) b := by
  let k (i : ℕ) := (i : ℝ) + 2
  have hk : Huge (U.cls k) := by
    rw [huge_iff]
    intro n
    apply (U.cls_lt (fun _ => (n : ℝ)) k).mpr
    apply UFrame.omega_le_atTop
    filter_upwards [eventually_ge_atTop n] with i hi
    exact lt_of_le_of_lt (Nat.cast_le.mpr hi) (lt_add_of_pos_right _ (by norm_num))
  have pick (i) : ∃ T : ℝ, (∀ b, Warm H g P T (exp (-((k i ^ 3)⁻¹ * T))) b) ∧ k i ^ 8 ≤ T := by
    have h₁ : 1 < k i := by unfold k; linarith [(Nat.cast_nonneg (α:=ℝ) i)]
    have h₂ := one_lt_pow₀ h₁ (by decide : 3 ≠ 0)
    exact ((pairs hf h (by positivity) (inv_lt_one_of_one_lt₀ h₂)).and_eventually
      (eventually_ge_atTop _)).exists
  choose T hw ht using pick
  have he : ∀ᶠ i in U.f, k i ^ 8 ≤ T i := Eventually.of_forall ht
  refine ⟨fun i => ⟨T i,T i/k i,⌈T i/k i^2⌉₊,(k i^3)⁻¹*T i⟩, ?_, hw⟩
  constructor <;> growth [he,hk]

variable {p : ℕ → Pace}

theorem Rush.congr (h : Rush p) {q : ℕ → Pace} (he : p =ᶠ[U.f] q) : Rush q := by
  have eq (f : Pace → ℝ) : U.cls (fun i => f (p i)) = U.cls (fun i => f (q i)) :=
    U.cls_eq.mpr (he.mono fun i hi => congrArg f hi)
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  constructor
  all_goals
    simp only [← eq Pace.T, ← eq Pace.t, ← eq (fun a => a.s),
      ← eq Pace.η, ← eq (fun a => log a.T)]
    assumption

theorem Rush.refocus (h : Rush p) {P : Pace → Prop} (he : ∀ᶠ i in U.f, P (p i)) :
    ∃ q, Rush q ∧ ∀ i, P (q i) := by
  classical
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨fun i => if P (p i) then p i else p n,h.congr (he.mono fun _ hi => (ite_eq_left hi).symm),
    fun i => ?_⟩
  dsimp only
  split <;> assumption

variable {G K : Type} [Group G] [TopologicalSpace G]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Sieve at our scales. -/
def Sharp (R : Rows G K) (H : OpenSubgroup G) (q : Pace) : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (f : G →* A)
    (s : R.ι → Finset A), (∀ j, ∀ x ∈ s j, ∃ g, f g = x ∧ g * (R.frame j)⁻¹ ∈ H) →
    (∀ j, exp (-2*q.η) * Fintype.card A ≤ (s j).card) →
    ∃ g : R.ι → G, (∀ i, ∃ j, f (g i) ∈ s j) ∧ ApproxBasis (R.row ∘ g) q.s

theorem Rush.sharp [IsTopologicalGroup G] [CompactSpace G] (h : Rush p)
    {R : Rows G K} {H : OpenSubgroup G} (hs : StableOn R H) :
    ∀ᶠ i in U.f, Sharp R H (p i) := by
  obtain ⟨d,r,hd⟩ := R.sieve hs
  let M (q : Pace) := ⌈exp (3*q.η)⌉₊
  let b := ((resChar K).val : ℝ)
  have h₁ : ∀ᶠ i in U.f, (b^(p i).s)⁻¹ * M (p i)^d ≤ (b^d)⁻¹ := by
    growth [h.s, h.η, h.ηs, resChar_real_gt K]
  have h₂ : ∀ᶠ i in U.f, (d : ℝ) * r < M (p i) * exp (-2*(p i).η) := by
    growth [h.η]
  filter_upwards [h₁,h₂] with i hi he A _ _ f s hsub hcard
  refine hd A f s hsub (M (p i)) _ (fun j => ?_) hi
  have cap := mul_lt_mul_of_pos_right he
    (show (0:ℝ) < Fintype.card A by positivity)
  rw [mul_comm _ (Fintype.card A : ℝ), ←mul_assoc, mul_assoc (M (p i) : ℝ)] at cap
  exact_mod_cast cap.trans_le (mul_le_mul_of_nonneg_left (hcard j) (by positivity))

def Pace.R (q : Pace) := exp (q.t / 1000)
def Pace.J (q : Pace) := ⌈q.R⌉₊

theorem Rush.R (h : Rush p) : Huge (U.cls fun i => (p i).R) := by
  growth unfold [Pace.R] [h.t]

theorem Rush.eT (h : Rush p) : ∀ᶠ i in U.f, (p i).T < (p i).R := by
  growth unfold [Pace.R] [h.T,h.t,h.logT]

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
