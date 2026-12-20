module
public import OAI.NumberTheory.ShaAV.Torus.Euclidean
public import OAI.NumberTheory.ShaAV.AV.Basic
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Analyticity of regular maps

Local expression by an analytic function on the ambient affine space.
As consequences the Euclidean group is topological, and translations
are locally bi-Lipschitz.
-/

public section
noncomputable section

open Filter Topology Asymptotics
open OAI.NumberTheory.RankCircuits.EC

namespace SAV

attribute [local instance] PV.euclidean

namespace PV

variable {X Y : PV} {f : X → Y}

/-- A regular map in affine charts is the restriction of an analytic function. -/
theorem Reg.analytic_aff (hf : X.Reg Y f) {i : X.ι} {j : Y.ι} {x : X}
    (hi : X.coord x i ≠ 0) (hj : Y.coord (f x) j ≠ 0) :
    ∃ F : (X.ι → ℂ) → Y.ι → ℂ, AnalyticAt ℂ F (X.aff x i) ∧
      ∀ᶠ y in 𝓝 x, F (X.aff y i) = Y.aff (f y) j := by
  obtain ⟨d,g,hg,h⟩ := hf x
  choose P hP he using fun k => X.mem_forms.mp (h k)
  have he' (y : X) (k : Y.ι) :
      (P k).eval (X.aff y i) =
        ((X.coord y i)⁻¹ ^ d * g y) * Y.coord (f y) k := by
    rw [aff_eq_inv_smul, (hP k).eval_smul, ← ev_apply, he, mul_assoc]
    rfl
  have hn : (P j).eval (X.aff x i) ≠ 0 := by
    rw [he']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hi)) hg) hj
  have ha (k) : AnalyticAt ℂ (fun v => (P k).eval v) (X.aff x i) :=
    AnalyticOnNhd.eval_mvPolynomial (P k) _ trivial
  refine ⟨fun v k => (P k).eval v / (P j).eval v,
    AnalyticAt.pi fun k => (ha k).div (ha j) hn, ?_⟩
  have ht : Tendsto (fun y => (P j).eval (X.aff y i)) (𝓝 x)
      (𝓝 ((P j).eval (X.aff x i))) :=
    (ha j).continuousAt.tendsto.comp (X.euclid_aff hi)
  filter_upwards [ht.eventually_ne hn] with y hy
  funext k
  rw [he', he']
  rw [he'] at hy
  exact mul_div_mul_left _ _ (mul_ne_zero_iff.mp hy).1

theorem Reg.euclid_tendsto (hf : X.Reg Y f) (x : X) :
    Tendsto f (𝓝 x) (𝓝 (f x)) := by
  have hi : X.coord x (X.lead x) ≠ 0 := by simp
  have hj : Y.coord (f x) (Y.lead (f x)) ≠ 0 := by simp
  obtain ⟨F,hF,he⟩ := hf.analytic_aff hi hj
  have ht := hF.continuousAt.tendsto.comp (X.euclid_aff hi)
  rw [he.self_of_nhds] at ht
  exact Y.euclid_of_aff hj (ht.congr' he)

variable (X Y)

private def tensor (p : (X.ι → ℂ) × (Y.ι → ℂ)) (i : (X.prod Y).ι) : ℂ :=
  p.1 (ofLex i).1 * p.2 (ofLex i).2

private theorem analytic_tensor (p) : AnalyticAt ℂ (tensor X Y) p := by
  have h1 : AnalyticAt ℂ Prod.fst p := analyticAt_fst
  have h2 : AnalyticAt ℂ Prod.snd p := analyticAt_snd
  exact AnalyticAt.pi fun i =>
    (analyticAt_pi_iff.mp h1 (ofLex i).1).mul (analyticAt_pi_iff.mp h2 (ofLex i).2)

private theorem tensor_aff (x : X) (y : Y) (i : X.ι) (j : Y.ι) :
    tensor X Y (X.aff x i, Y.aff y j) = (X.prod Y).aff (x,y) (toLex (i,j)) :=
  funext fun _ => div_mul_div_comm ..

theorem euclid_prod (x : X) (y : Y) :
    Tendsto id (𝓝 (x,y)) (@_root_.nhds _ (X.prod Y).euclidean (x,y)) := by
  have hi : X.coord x (X.lead x) ≠ 0 := by simp
  have hj : Y.coord y (Y.lead y) ≠ 0 := by simp
  have hp : (X.prod Y).coord (x,y) (toLex (X.lead x, Y.lead y)) ≠ 0 := mul_ne_zero hi hj
  have ht := (X.analytic_tensor Y _).continuousAt.tendsto.comp
    (((X.euclid_aff hi).comp (continuous_fst.tendsto (x,y))).prodMk_nhds
      ((Y.euclid_aff hj).comp (continuous_snd.tendsto (x,y))))
  apply (X.prod Y).euclid_of_aff hp
  simp only [Function.comp_def, tensor_aff] at ht
  exact ht

end PV

namespace AV

variable (X : AV)

theorem euclid_group : IsTopologicalAddGroup X where
  continuous_add := continuous_iff_continuousAt.mpr fun ⟨x,y⟩ =>
    (X.reg_add.euclid_tendsto (x,y)).comp (X.euclid_prod _ x y)
  continuous_neg := continuous_iff_continuousAt.mpr X.reg_neg.euclid_tendsto

theorem analytic_add {x y : X} {i j k : X.ι}
    (hi : X.coord x i ≠ 0) (hj : X.coord y j ≠ 0) (hk : X.coord (x + y) k ≠ 0) :
    ∃ F : (X.ι → ℂ) × (X.ι → ℂ) → X.ι → ℂ,
      AnalyticAt ℂ F (X.aff x i, X.aff y j) ∧
      ∀ᶠ z in 𝓝 (x,y), F (X.aff z.1 i, X.aff z.2 j) = X.aff (z.1 + z.2) k := by
  have hp : (X.prod X).coord (x,y) (toLex (i,j)) ≠ 0 := mul_ne_zero hi hj
  obtain ⟨F,hF,he⟩ := X.reg_add.analytic_aff hp hk
  refine ⟨_, hF.comp_of_eq (X.analytic_tensor _ _) (X.tensor_aff _ _ _ _ _), ?_⟩
  filter_upwards [(X.euclid_prod _ x y).eventually he] with z hz
  rw [Function.comp_apply, PV.tensor_aff]
  exact hz

attribute [local instance] euclid_group

local notation "W" => World.inf 1

private theorem translate_bigO {α : Type*} {l : Filter α} {f g h : α → X} {x y : X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x)) (hh : Tendsto h l (𝓝 y)) :
    (fun a => X.chord W (f a + h a) (g a + h a)) =O[l]
      (fun a => X.chord W (f a) (g a)) := by
  let i := X.lead x
  let j := X.lead y
  let k := X.lead (x + y)
  have hi : X.coord x i ≠ 0 := by simp [i]
  have hj : X.coord y j ≠ 0 := by simp [j]
  have hk : X.coord (x+y) k ≠ 0 := by simp [k]
  obtain ⟨F,hF,he⟩ := X.analytic_add hi hj hk
  refine (X.theta_aff hk (hf.add hh) (hg.add hh)).1.trans (IsBigO.trans ?_ (X.theta_aff hi hf hg).2)
  have hb := hF.hasStrictFDerivAt.isBigO_sub.comp_tendsto
    ((((X.euclid_aff hi).comp hf).prodMk_nhds ((X.euclid_aff hj).comp hh)).prodMk_nhds
      (((X.euclid_aff hi).comp hg).prodMk_nhds ((X.euclid_aff hj).comp hh)))
  rw [← isBigO_norm_right] at hb ⊢
  refine hb.congr' ?_ ?_
  · filter_upwards [(hf.prodMk_nhds hh).eventually he, (hg.prodMk_nhds hh).eventually he]
      with a hf' hg' using congrArg₂ (· - ·) hf' hg'
  · filter_upwards with a
    simp [Prod.norm_def]

/-- Chordal distance near the diagonal is comparable to chord of difference from zero. -/
theorem theta_sub (x : X) :
    (fun z => X.chord W (z.1 - z.2) 0) =Θ[𝓝 (x,x)] (fun z => X.chord W z.1 z.2) := by
  have hf : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuous_fst.continuousAt
  have hg : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuous_snd.continuousAt
  have hd := hf.sub hg
  rw [sub_self] at hd
  constructor
  · simpa [sub_eq_add_neg] using X.translate_bigO hf hg hg.neg
  · simpa using X.translate_bigO hd tendsto_const_nhds hg

end AV
end SAV
