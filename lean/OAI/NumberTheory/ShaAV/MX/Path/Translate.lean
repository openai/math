module

public import OAI.NumberTheory.ShaAV.MX.Path.Space
public import OAI.NumberTheory.ShaAV.MX.Path.AdmKit
public import OAI.NumberTheory.ShaAV.Inf.Group
public import OAI.NumberTheory.ShaAV.Line.Shift
import OAI.NumberTheory.ShaAV.MX.Path.Add
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Translating waves of evaluations

Use the compensating linear factor from `ShiftLaw`, with a small
degree allowance for the frame, to embed simultaneous evaluations of
translated sections into a slightly larger space.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.MX.Path

variable {X : AV} (b : X.ι → ℂ) (l n : ℕ)
variable {σ S : Type} (x : S → X.Arc (Unit ⊕ σ)) (y : X.Arc Unit)

/-- Sites after translation. -/
@[expose] def moved (s : S) : X.Arc (Unit ⊕ σ) := x s + y.rename (Sum.inl (β := σ))


private def site (s : S) : (X.prod X.toPV).Arc (Unit ⊕ σ) :=
  (x s).pair (y.rename Sum.inl)

private def Good (G : X × X → ℂ) : Prop :=
  (∀ s, (X.prod X.toPV).RegAt (site x y s).base G) ∧
  (fun s => (site x y s).eval G) ∈ space b l x n

variable [X.Standard] (hx : ∀ s, frame X b l (x s).base ≠ 0)

include hx in
private lemma good_pure {f g : X → ℂ} (hf : f ∈ X.forms (4^l*n))
    (hg : X.RegAt y.base g) :
    Good b l n x y (((f / frame X b l ^ n) ∘ Prod.fst) * (g ∘ Prod.snd)) := by
  let P := X.prod X.toPV
  let F := f / frame X b l ^ n
  have hr (s) : X.RegAt (x s).base F :=
    X.regAt_div hf (X.pow_mem (frame_mem X b l) n) (pow_ne_zero _ (hx s))
  have h₁ (s) : P.RegAt (site x y s).base (F ∘ Prod.fst) :=
    PV.RegAt.comp (hr s) (X.reg_fst _)
  have h₂ (s) : P.RegAt (site x y s).base (g ∘ Prod.snd) :=
    PV.RegAt.comp hg (X.reg_snd _)
  refine ⟨fun s => (h₁ s).mul (h₂ s), ?_⟩
  convert out_mem b l x hf (y.eval g) using 1
  funext s
  rw [PV.Inf.eval_mul _ (h₁ s) (h₂ s), ← (site x y s).push_eval (X.reg_fst _) (hr s),
    ← (site x y s).push_eval (X.reg_snd _) hg]
  change (site x y s).fst.eval F * (site x y s).snd.eval g = _
  rw [site, PV.Inf.pair_fst, PV.Inf.pair_snd, PV.Inf.rename_eval, out]
  unfold F
  rw [frameEval_ratio b l _ (hx s) hf]

include hx in
private lemma good_split {D : ℕ} {H : X → ℂ}
    (hH : H ∈ X.forms D) (hy : H y.base ≠ 0)
    {G : X × X → ℂ}
    (h : G ∈ Submodule.span ℂ {g | ∃ v ∈ X.forms (4^l*n), ∃ w ∈ X.forms D,
      g = fun p => v p.1 * w p.2}) :
    Good b l n x y (G * ((frame X b l ^ n) ∘ Prod.fst * (H ∘ Prod.snd))⁻¹) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,hv,w,hw,rfl⟩ := h
    convert good_pure b l n x y hx hv (X.regAt_div hw hH hy) using 1
    funext p
    simp [div_eq_mul_inv]
    ring
  | zero =>
    rw [zero_mul]
    refine ⟨fun _ => .zero, ?_⟩
    simp only [PV.Inf.eval_zero]
    exact (space b l x n).zero_mem
  | add _ _ _ _ h₁ h₂ =>
    rw [add_mul]
    refine ⟨fun s => (h₁.1 s).add (h₂.1 s), ?_⟩
    simp only [PV.Inf.eval_add _ (h₁.1 _) (h₂.1 _)]
    exact (space b l x n).add_mem h₁.2 h₂.2
  | smul c _ _ ih =>
    rw [smul_mul_assoc]
    refine ⟨fun s => (PV.RegAt.const c).mul (ih.1 s), ?_⟩
    simp only [PV.Inf.eval_smul _ c (ih.1 _)]
    exact (space b l x n).smul_mem c ih.2

private def fee (l n : ℕ) := 4^l*n + (4^l - 1)

private def topDeg (m : ℕ) := m * (m+1)

/-- Corrected shift. With n-block input this lands at degree n+1. -/
private def corr (h f : X → ℂ) : X × X → ℂ :=
  (fun p => X.shift (fee l n) p.1 p.2 *
    (f * h^(4^l-1)) (p.1+p.2) * h (p.1 - fee l n • p.2)) *
    (((frame X b l ^ (n+1)) ∘ Prod.fst) * ((h ^ topDeg (fee l n)) ∘ Prod.snd))⁻¹

variable [ShiftLaw] {h : X → ℂ} (hh : h ∈ X.forms 1) (hy : h y.base ≠ 0)

include hx hh hy in
private lemma good_corr {f} (hf : f ∈ X.forms (4^l*n)) :
    Good b l (n+1) x y (corr b l n h f) := by
  have hm : fee l n + 1 = 4^l * (n+1) := by
    rw [fee, Nat.mul_succ, add_assoc, Nat.sub_add_cancel (one_le_pow₀ (by decide))]
  have hp (k) : h^k ∈ X.forms k := by simpa using X.pow_mem hh k
  refine good_split b l (n+1) x y hx (hp _) (pow_ne_zero _ hy) ?_
  rw [← hm]
  exact ShiftLaw.split X (X.mul_mem hf (hp _)) hh

private def wave (h f : X → ℂ) (s : S) := (site x y s).eval (corr b l n h f)

variable (hz : ∀ s, frame X b l (moved x y s).base ≠ 0)

include hx hh hy hz in
private lemma wave_block {f} (hf : f ∈ X.forms (4^l*n)) :
    wave b l n x y h (frame X b l ^ n) * out b l (moved x y) n f 1 ∈
      space b l x (n+1) := by
  have hc := good_corr b l n x y hx hh hy hf
  convert hc.2 using 1
  funext s
  let F := frame X b l ^ n
  have hF := X.pow_mem (frame_mem X b l) n
  let R (g : X → ℂ) := (g / F) ∘ fun p : X × X => p.1 + p.2
  let t := site x y s
  have pair {g} (hg : g ∈ X.forms (4^l*n)) :
      (X.prod X.toPV).RegAt t.base (R g) ∧
      t.eval (R g) = frameEval X b l n (moved x y s) g := by
    have hr : X.RegAt (moved x y s).base (g / F) :=
      X.regAt_div hg hF (pow_ne_zero _ (hz s))
    exact ⟨hr.comp (φ := fun p : (X.prod X.toPV) => p.1 + p.2) (x := t.base) X.reg_add, (t.push_eval X.reg_add hr).symm.trans
      (frameEval_ratio b l _ (hz s) hg)⟩
  have e : corr b l n h F * R f = corr b l n h f * R F := by
    funext p
    simp [corr, R, div_eq_mul_inv]
    ring
  have ht := congrArg t.eval e
  rw [t.eval_mul ((good_corr b l n x y hx hh hy hF).1 s) (pair hf).1,
    t.eval_mul (hc.1 s) (pair hF).1, (pair hf).2, (pair hF).2,
    frameEval_frame b l _ (hz s), mul_one] at ht
  rw [Pi.mul_apply, out, map_one, mul_one]
  exact ht

include hx hy hz in
private lemma wave_unit (s : S) (h₁ : h (moved x y s).base ≠ 0)
    (h₂ : h ((x s).base - fee l n • y.base) ≠ 0) :
    IsUnit (wave b l n x y h (frame X b l ^ n) s) := by
  rw [wave, PV.Inf.unit_eval]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (ShiftLaw.ne X _ _ _)
      (mul_ne_zero (pow_ne_zero _ (hz s)) (pow_ne_zero _ h₁))) h₂)
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (hx s)) (pow_ne_zero _ hy)))

variable {K : Amb} (hX : X.Defined K) (hb : ∀ i, b i ∈ K)

include hX hb in
private lemma corr_act (g : AutC) (hg : Fixes g K)
    (hhg : ∀ z, h (X.act g z) = g (h z)) (p : X × X) :
    corr b l n h (frame X b l ^ n) ((X.prod X.toPV).act g p) =
      g (corr b l n h (frame X b l ^ n) p) := by
  have hs := hX hg
  have hF (z) : frame X b l (X.act g z) = g (frame X b l z) := by
    simp [frame, hs.normer_act, ← hs.act_nsmul, dotProduct, hs.coord_act,
      show ∀ i, g (b i) = b i from fun i => hg _ (hb i)]
  simp [corr, hs.act_prod hs.toStable, ShiftLaw.equivariant X hs,
    ← hs.act_add, ← hs.act_sub, ← hs.act_nsmul, hhg, hF]


omit [X.Standard] [ShiftLaw] in
include hX in
private lemma avoids (A : Set X) (hA : A.Finite) :
    ∃ h ∈ X.forms 1, (∀ g, Fixes g K → ∀ z, h (X.act g z) = g (h z)) ∧
      ∀ z ∈ A, h z ≠ 0 := by
  classical
  let L := Submodule.span ℚ (Set.range X.var)
  haveI : Finite A := hA
  let e (z : A) : L →ₗ[ℚ] ℂ := ⟨⟨fun f => f.1 z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hp (z) : LinearMap.ker (e z) ≠ ⊤ := by
    intro h
    let f : L := ⟨X.var (X.lead z), Submodule.subset_span (Set.mem_range_self _)⟩
    have h₁ : f ∈ LinearMap.ker (e z) := by rw [h]; trivial
    exact one_ne_zero ((X.coord_lead z).symm.trans h₁)
  obtain ⟨⟨f,hf⟩,he⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hp
  have hL : L ≤ (X.forms 1).restrictScalars ℚ :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact X.var_mem i)
  refine ⟨f, hL hf, fun g hg z => ?_, fun z hz => he ⟨z,hz⟩⟩
  clear he
  induction hf using Submodule.span_induction with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact (hX hg).coord_act _ _
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul _ _ _ ih => simp [ih, Rat.smul_def]

include hx hz hX hb in
lemma translate [Finite σ] [Finite S] [AdmKit] [NumberField K]
    (hxA : ∀ s, (x s).Adm K) (hyA : y.Adm K) :
    ∃ u : S → Series σ, (∀ s, Adm K (u s)) ∧ (∀ s, IsUnit (u s)) ∧
      ∀ t, ∀ f ∈ X.forms (4^l*(n*t)), ∀ a,
        u^t * out b l (moved x y) (n*t) f a ∈ space b l x ((n+1)*t) := by
  let A := insert y.base (Set.range (fun s => (moved x y s).base) ∪
    Set.range fun s => (x s).base - fee l n • y.base)
  obtain ⟨h,hh,hact,hn⟩ := avoids hX A
    (((Set.finite_range _).union (Set.finite_range _)).insert _)
  have hy : h y.base ≠ 0 := hn _ (Set.mem_insert ..)
  refine ⟨wave b l n x y h (frame X b l ^ n), fun s => ?_, fun s => ?_, ?_⟩
  · exact ((hxA s).pair (hyA.rename Sum.inl)).eval (hX.pv.prod hX.pv)
      (fun g hg => corr_act b l n hX hb g hg (hact g hg))
  · exact wave_unit b l n x y hx hy hz s
      (hn _ (.inr (.inl ⟨s,rfl⟩))) (hn _ (.inr (.inr ⟨s,rfl⟩)))
  · intro t f hf
    exact extend_out b l x _ _
      (fun _ => wave_block b l n x y hx hh hy hz) t hf

end SAV.MX.Path
