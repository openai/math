/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Quant
import Mathlib.Analysis.SpecialFunctions.Log.Base
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.NSA.REval
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

/-- Log-cardinality budget for packing at scale z. -/
def PackLog {g : Scale} (z : g.R) (A : Obj.{0}) : Prop :=
  hlog (hcard A) ≼ₐ[z.val] 1

variable {A I : Obj.{0}}

@[internal] def hsplice (p : A ⟶ᵢ fixed Bool) (f g : A ⟶ᵢ I) :
    A ⟶ᵢ I := ★(splice p f g)

@[internal] def hrotate (σ : HPerm A) (f : A ⟶ᵢ I) :
    A ⟶ᵢ I := ★(fun a => f (σ a))


lemma hsplice_apply (p : A ⟶ᵢ fixed Bool) (f g : A ⟶ᵢ I) (a : A) :
    hsplice p f g a = if p a = std true then g a else f a := by
  standardize
  cases hp : p a <;> simp [splice, hp]

lemma hrotate_apply (σ : HPerm A) (f : A ⟶ᵢ I) (a : A) :
    hrotate σ f a = f (σ a) := by standardize; rfl

private lemma pack_hyper [ha : HFinite A] [hne : Nonempty A] (f : A ⟶ᵢ I) :
    ∃ S : HFinset (A ⟶ᵢ I),
      (HFinset.card S : ℝˢ) ≤ 2*((hcard A : ℝˢ)+1)*hcard A+1 ∧
      f ∈ S ∧ (∀ a, iconst A (f a) ∈ S) ∧
      ∀ (F : (A ⟶ᵢ I) ⟶ᵢ fixed ℝ) (ε : ℝˢ), 0 ≤ ε →
      (∀ σ, hrotate σ f ∈ S → |F (hrotate σ f) - F f| ≤ ε) →
      (∀ p g h, g ∈ S → h ∈ S → hsplice p g h ∈ S → hsplice p h g ∈ S →
        |(F (hsplice p g h) + F (hsplice p h g)) - (F g + F h)| ≤ ε) →
      |F f - hexpect (HDist.unif A) (fun a => F (iconst A (f a)))| ≤
        (hlog (hcard A) / std (Real.log 2) + 2)*ε := by
  standardize with ha hne
  let := Fintype.ofFinite A
  have hc := Fintype.card_pos (α := A)
  obtain ⟨S,c,u,v,q⟩ := pack_support f
  refine ⟨S, ?_, u, v, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact_mod_cast c
  intro F ε hε hp hs
  have h := q F ε hp hs
  rw [FProb.eval_uniform]
  rw [Finset.expect_eq_sum_div_card] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
  rw [← Real.natCeil_logb_natCast, Nat.card_eq_fintype_card]
  norm_num
  have hn : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast hc
  have k := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hn)
  unfold Real.logb at *
  linarith only [k]

variable {g : Scale} [HFinite A] [Nonempty A]

open HMeasure
variable [Testable A]

/-- Packing identity. Input tables need only range in some internal alphabet `I`. -/
theorem pack {z : g.R} (ha : PackLog z A) {F : (A ⟶ᵢ I) → g.R} (hf : Legal F)
    (hp : ∀ σ f, F (hrotate σ f) =ₐ[z] F f)
    (hs : ∀ p g h, F (hsplice p g h) + F (hsplice p h g) =ₐ[z] F g + F h)
    (f : A ⟶ᵢ I) :
    F f =ₐ[z] rexpect (HDist.unif A) (fun a => F (iconst A (f a))) := by
  obtain ⟨S,c,u,v,q⟩ := pack_hyper f
  have : SlimSupport (count S) := by
    rw [slim_iff, supp_count]
    trop [testable_card A]
  obtain ⟨G,hG⟩ := hf.approxRes_on (count S)
  rw [supp_count] at hG
  have p : G f =ₐ[z.val] hexpect (HDist.unif A) (fun a => G (iconst A (f a))) := by
    let B := hlog (hcard A) / std (Real.log 2) + 2
    have h2 : 0 < std (Real.log 2) := by standardize; exact Real.log_pos (by norm_num)
    have hb : B ≼ₐ[z.val] 1 := by unfold PackLog at ha; unfold B; trop
    unfold AlmostEq
    set D := G f - _
    by_contra hn
    let ε := |D| / max 1 B / 2
    have he : 0 < ε ∧ 1 ≼ₐ[z.val] ε := by unfold ε; trop only [hn,hb]
    have e : |D| ≤ B * ε := by
      refine q G ε he.1.le ?_ ?_
      · intro σ h
        rtrop only [hp σ f, hG _ h,hG _ u,he]
      · intro p x y hx hy ha hb
        rtrop only [hs p x y,hG _ hx,hG _ hy,hG _ ha,hG _ hb,he]
    have m : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have t : 2 * (max 1 B * ε) = |D| := by unfold ε; field_simp
    trop +ring over ℝˢ only [t,m,e,he,(B-max 1 B)*ε]
  have m : hexpect (HDist.unif A) (fun a => G (iconst A (f a))) =ₐ[g.v]
      (rexpect (HDist.unif A) (fun a => F (iconst A (f a)))).val :=
    reval_approx (HDist.measure (HDist.unif A))
      (f := fun a => F (iconst A (f a)))
      (g := fun a => G (iconst A (f a)))
      (by legal) (fun a => hG _ (v a))
  rtrop only [p,m,hG _ u]

theorem pack_exact (ha : g.Mod (hlog (hcard A))) {F : (A ⟶ᵢ I) → g.R} (hf : Legal F)
    (hp : ∀ σ f, F (hrotate σ f) = F f)
    (hs : ∀ p g h, F (hsplice p g h) + F (hsplice p h g) = F g + F h)
    (f : A ⟶ᵢ I) :
    F f = rexpect (HDist.unif A) (fun a => F (iconst A (f a))) := by
  have hL : PackLog (g.res g.v) A := by unfold PackLog; rtrop only [ha]
  have h := pack hL hf (fun σ f => by rw [hp]; trop only)
    (fun p f h => by rw [hs]; trop only) f
  rtrop only [h]

end OAI.NumberTheory.RankCircuits.Pas
