/- Changed for OAI.NumberTheory.EllipticRank: omit unused section variable. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Mixing
public import Mathlib.Analysis.Convex.Cone.Extension
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.NSA.HMeasure
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open Growth NSA
open scoped Topology


namespace HSpan

def Bdd {I : Type*} (F : I → ℝ) : Prop := ∃ c, ∀ i, |F i| ≤ c

lemma Bdd.neg {I : Type*} {F : I → ℝ} (h : Bdd F) : Bdd (-F) :=
  h.imp fun _ hc i => by simpa using hc i

def Space (I : Type*) : Submodule ℝ (I → ℝ) where
  carrier := {F | Bdd F}
  add_mem' := by
    rintro _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d, fun i => (abs_add_le ..).trans (add_le_add (hc i) (hd i))⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a _ ⟨c,hc⟩
    exact ⟨|a| *c, fun i => by rw [Pi.smul_apply,smul_eq_mul,abs_mul]; gcongr; exact hc i⟩

variable {I : Obj} [Testable I] (μ : HMeasure I)

/-- Approximate lower hull, epigraph cone (orientation φ(F,t)=t-M(F)). -/
def cone : PointedCone ℝ (Space I × ℝ) where
  carrier := {p | ∃ f : I → ℝˢ, Legal f ∧ (∀ i, std (p.1.val i) ≤ₐ[2] f i) ∧
    heval μ f ≤ₐ[2] std p.2}
  zero_mem' :=
    ⟨fun _ => 0, by legal, fun _ => AlmostLE.refl _, by rw [heval_zero]; exact AlmostLE.refl _⟩
  add_mem' := by
    rintro p q ⟨f,hf,lf,h⟩ ⟨g,hg,lg,e⟩
    refine ⟨fun i => f i + g i, by legal, fun i => ?_, ?_⟩
    · change std (p.1.val i + q.1.val i) ≤ₐ[2] _
      rw [std_add]
      exact (lf i).add (lg i)
    · rw [heval_add μ hf hg, Prod.snd_add,std_add]
      exact h.add e
  smul_mem' := by
    rintro ⟨a,ha⟩ p ⟨f,hf,lf,h⟩
    shadow_part ℝˢ at ha
    have lift {x y : ℝˢ} (k : x ≤ₐ[2] y) : std a * x ≤ₐ[2] std a * y := by
      trop +ring only [k,ha,std a*(x-y)]
    refine ⟨fun i => std a * f i, by legal, fun i => ?_, ?_⟩
    · change std (a * p.1.val i) ≤ₐ[2] _
      rw [std_mul]
      exact lift (lf i)
    · change heval μ _ ≤ₐ[2] std (a * p.2)
      rw [std_mul,heval_mul μ _ hf]
      exact lift h

open HMeasure

lemma cone_zero (hm : mass μ ≼ 1) (a) : (0,a) ∈ cone μ → 0 ≤ a := by
  rintro ⟨f,hf,h,e⟩
  change (∀ i, (0:ℝˢ) ≤ₐ[2] f i) at h
  change heval μ f ≤ₐ[2] std a at e
  obtain ⟨c,hc,_,b⟩ := (show Legal (fun i => max (-f i) 0) by legal).exists_tiny_bound (G:=⊥)
    (fun i => by trop only [h i])
  have l := heval_mono μ (show Legal (fun _ : I => -c) by legal) hf
    (fun i => by trop only [b i])
  rw [heval_const] at l
  rw [HasSt.zero.le (HasSt.of_std a)]
  trop only [hm,e,hc,l]

lemma cone_dense (hm : mass μ ≼ 1) (x : Space I) :
    ∃ t, (x,t) ∈ cone μ := by
  obtain ⟨c,hc⟩ := x.property
  refine ⟨sts (mass μ) * c,fun _ => std c, by legal,
    fun i => AlmostLE.of_le (std_strictMono.monotone (le_of_abs_le (hc i))), ?_⟩
  rw [heval_const]
  exact AlmostEq.le ((has_sts hm).mul (HasSt.of_std c))

lemma separator (hm : mass μ ≼ 1) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, ∀ (x : Space I) (t : ℝ), (x,t) ∈ cone μ → g x.val ≤ t := by
  let p := (LinearMap.snd ℝ (Space I) ℝ).toPMap (LinearMap.fst ..).ker
  have pos (z : p.domain) : z.val ∈ cone μ → 0 ≤ p z := by
    rcases z with ⟨⟨x,t⟩,h⟩
    change x = 0 at h
    subst x
    exact cone_zero μ hm t
  have d (z : Space I × ℝ) : ∃ w : p.domain, w.val + z ∈ cone μ := by
    rcases z with ⟨x,t⟩
    obtain ⟨a,h⟩ := cone_dense μ hm x
    exact ⟨⟨(0,a-t),rfl⟩, by simpa⟩
  obtain ⟨f,hf,nonneg⟩ := riesz_extension _ _ pos d
  obtain ⟨g,hg⟩ := (-(f.comp (LinearMap.inl ..))).exists_extend
  refine ⟨g,fun x t h => ?_⟩
  have z := nonneg (x,t) h
  rw [show (x,t)=(x,0)+(0,t) by simp,map_add] at z
  have : g x.val = - f (x,0) := DFunLike.congr_fun hg x
  rw [this, neg_le_iff_add_nonneg]
  simpa [show f (0,t) = t from hf ⟨_,rfl⟩,add_comm] using z

def Extends (M : Span I) : Prop :=
  ∀ (F : I → ℝ), Bdd F → ∀ (f : I → ℝˢ), Legal f → (∀ i, std (F i) ≤ₐ[2] f i) →
    std (M.eval F) ≤ₐ[2] heval μ f

theorem exists_extends (hm : mass μ ≼ 1) : ∃ M, Extends μ M := by
  obtain ⟨g,hg⟩ := separator μ hm
  have pos F C (h : ∀ i, 0 ≤ F i ∧ F i ≤ C) : 0 ≤ g F := by
    have b : Bdd F := ⟨C,fun i => by rw [abs_of_nonneg (h i).1]; exact (h i).2⟩
    rw [← neg_nonpos, ← map_neg]
    refine hg ⟨-F,b.neg⟩ _ ⟨fun _ => 0, by legal,
      fun i => AlmostLE.of_le (std_strictMono.monotone (neg_nonpos.mpr (h i).1)), ?_⟩
    rw [heval_zero]
    exact AlmostLE.refl _
  refine ⟨⟨g,pos⟩,fun F hF f hf h => tiny_of_le_real ?_⟩
  intro c hc
  change |max (std (g F) - heval μ f) 0| ≤ std c
  have hi : ¬ heval μ f ≤ std (g F-c) :=
    fun hx => (sub_lt_self _ hc).not_ge (hg ⟨F,hF⟩ _ ⟨f,hf,h,.of_le hx⟩)
  rw [std_sub] at hi
  shadow_part ℝˢ at hc
  trop only [hi,hc]


variable {μ}

omit [Testable I] in
lemma bdd_of_st (F : I → ℝ) (f : I → ℝˢ) (hf : Legal f) (h : ∀ i, HasSt (f i) (F i)) :
    Bdd F := by
  obtain ⟨c,hc,_,b⟩ := hf.exists_mod_bound (G:=⊥) (fun i => by trop only [h i])
  exact ⟨sts c,fun i => ((h i).abs.le (has_sts (by trop only [hc]))).mpr (.of_le (b i))⟩

lemma Extends.eq {M : Span I} (hm : Extends μ M)
    (F : I → ℝ) (f : I → ℝˢ) (hf : Legal f) (h : ∀ i, HasSt (f i) (F i)) :
    HasSt (heval μ f) (M.eval F) := by
  have b := bdd_of_st F f hf h
  have l := hm F b f hf (fun i => by trop only [h i])
  have r := hm (-F) b.neg (fun i => 0 - f i) (by legal)
    (fun i => by rw [Pi.neg_apply,std_neg]; trop only [h i])
  rw [map_neg,std_neg,heval_sub _ (by legal) hf, heval_zero] at r
  trop only [l,r]
