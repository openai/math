module

public import OAI.Yamabe.Gauge.PairQuasiIsomorphism
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import OAI.Analysis.Fredholm.LocalIndex
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-!
# Inverse germ from an exact cone

`OperatorPair.QuasiIso` has an exact cone. Crucially this exactness splits in our
Fredholm context (`QuasiIso.rightInverse_cokernelCone`). We first prove these
linear facts, and then a nonlinear local solvability statement
(`inverse_germ`), with an extra parameter to allow us to perturb the
equations later.

Schematically: suppose we are comparing root problems for equations
`f` and `g` by `F` with `g∘F = b·f`; we are at a pair of corresponding
roots; the linearization gives a quasi-isomorphism. Choose a right
inverse `r=(R,S)` of the final arrow in the cone. To invert `F` on
nearby `y` in a gauge slice we solve

    f(x) = Rz,   F(x) = k.y + Sz

for `(x,k,z)`. Local existence and uniqueness by the implicit function
theorem. Now, if `y` (hence `k.y`) is a root, then

    g(F(x)-Sz) - g(F(x)) + b(x)Rz = 0.

By choice of `r`, the LHS has derivative identity in `z` at the
reference point. Thus `z=0` by implicit uniqueness, as needed
to lift the root (`no_error`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Gauge.OperatorPair

variable {G X Y G' X' Y' : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

variable (P : OperatorPair G X Y) (Q : OperatorPair G' X' Y')
    (a : X →L[ℝ] X') (b : Y →L[ℝ] Y')

open Function

/-- Last arrow in the mapping cone. -/
def cokernelCone : Y × X' →L[ℝ] Y' := b.coprod (-Q.D)

theorem cokernelCone_apply (w) : Q.cokernelCone b w = b w.1 - Q.D w.2 := by
  rw [sub_eq_add_neg]; rfl

variable {P Q a b}

/-- On a quasi-isomorphism the last arrow is surjective. -/
theorem QuasiIso.surjective_cokernelCone (h : P.QuasiIso Q a b) :
    Surjective (Q.cokernelCone b) := by
  intro y'
  obtain ⟨y,x',hx'⟩ := h.cokernel_surjective y'
  exact ⟨(y,-x'), by rw [cokernelCone_apply, map_neg, hx']; abel⟩

theorem QuasiIso.fill (h : P.QuasiIso Q a b) (y : Y) (u : X') (hu : Q.D u = b y) :
    ∃ x h, P.D x = y ∧ a x - Q.L h = u := by
  obtain ⟨x,rfl⟩ := h.cokernel_injective y ⟨u,hu⟩
  obtain ⟨z,hz,k,hk⟩ := h.kernel_surjective (u - a x) (by rw [map_sub, h.square, hu, sub_self])
  exact ⟨x+z,-k, by rw [map_add, hz, add_zero], by rw [map_add, map_neg, hk]; abel⟩

/-- Cone inverse criterion used for local implicit function arguments. -/
theorem QuasiIso.bijective_cone
    (h : P.QuasiIso Q a b) (hp : P.Free) (hq : Q.Free)
    {B : X →L[ℝ] G} (hB : P.IsLeftInverse B)
    {r : Y' →L[ℝ] Y × X'} (hr : RightInverse r (Q.cokernelCone b))
    (T : X × G' × Y' →L[ℝ] Y × X' × G)
    (hT : ∀ x k z, T (x,k,z) = (P.D x - (r z).1, a x - Q.L k - (r z).2, B x)) :
    Bijective T := by
  have rz (z) : b (r z).1 - Q.D (r z).2 = z := by rw [← cokernelCone_apply]; exact hr z
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,k,z⟩ he
    rw [hT] at he
    have h1 : P.D x = (r z).1 := sub_eq_zero.mp (congrArg Prod.fst he)
    have h2 : a x - Q.L k = (r z).2 :=
      sub_eq_zero.mp (congrArg Prod.fst (congrArg Prod.snd he))
    have h3 : B x = 0 := congrArg Prod.snd (congrArg Prod.snd he)
    have : z = 0 := by rw [← rz z, ← h1, ← h2, map_sub, hq.is_complex, sub_zero, h.square, sub_self]
    subst z
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hk := sub_eq_zero.mp h2
    obtain ⟨g,hg⟩ := h.kernel_injective x h1 ⟨k,hk.symm⟩
    have hg0 : g = 0 := by rw [← hB g, hg, h3]
    have hx : x = 0 := by rw [← hg, hg0, map_zero]
    have hk0 : k = 0 := hq.gauge_injective (by rw [← hk, hx, map_zero, map_zero])
    rw [hx, hk0]
    rfl
  · rintro ⟨y,u,g⟩
    let z := Q.D u - b y
    have eq : Q.D (u + (r z).2) = b (y + (r z).1) := by
      rw [map_add, map_add, add_comm (b y)]
      exact (sub_eq_sub_iff_add_eq_add.mp (rz z)).symm
    obtain ⟨x,k,hx,hk⟩ := h.fill _ _ eq
    obtain ⟨l,hl⟩ := h.gauge (g - B x)
    refine ⟨(x + P.L (g - B x), k + l, z), ?_⟩
    rw [hT]
    congr 1
    · rw [map_add, hp.is_complex, add_zero, hx, add_sub_cancel_right]
    congr 1
    · rw [map_add, map_add, hl, add_sub_add_right_eq_sub, hk, add_sub_cancel_right]
    · rw [map_add, hB, add_sub_cancel]

variable [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace G']

/-- Surjectivity splits thanks to the Fredholm operator sitting inside. -/
theorem QuasiIso.rightInverse_cokernelCone (h : P.QuasiIso Q a b) (hq : Q.IsFredholm) :
    ∃ r : Y' →L[ℝ] Y × X', RightInverse r (Q.cokernelCone b) := by
  obtain ⟨B,_,hf⟩ := hq.exists_fredholm_augmentation
  obtain ⟨n,C,hC⟩ := hf.exists_column
  obtain ⟨R,hR⟩ := (hf.coprod C).exists_rightInverse hC
  let J := Q.cokernelCone b
  obtain ⟨T,hT⟩ := LinearMap.exists_rightInverse_of_surjective J.toLinearMap
    (LinearMap.range_eq_top.mpr h.surjective_cokernelCone)
  let S := (T.comp ((LinearMap.fst ℝ Y' G').comp C.toLinearMap)).toContinuousLinearMap
  have hs (v) : J (S v) = (C v).1 := LinearMap.congr_fun hT (C v).1
  refine ⟨( (-ContinuousLinearMap.inr ℝ Y X').coprod S).comp
    (R.comp (.inl ..)), fun y => ?_⟩
  change J (-(0,(R (y,0)).1) + S (R (y,0)).2) = y
  rw [map_add, map_neg, hs, cokernelCone_apply]
  change -(b 0 - _) + _ = _
  rw [map_zero, zero_sub, neg_neg]
  exact congrArg Prod.fst (hR (y,0))

end Yamabe.Gauge.OperatorPair

end

public noncomputable section

open Filter Set Function Topology
open scoped ContDiff
namespace Yamabe.Degree.Naturality.PerturbationLift
open Yamabe.Gauge

variable {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Local continuous germ inverse for solving the equation at zero. -/
private theorem implicitWeak {F : X × Z → Y} {x : X} {z : Z} (hz : F (x,z) = 0)
    (hF : ContDiffAt ℝ ∞ F (x,z))
    (hi : Bijective (fderiv ℝ (fun w => F (x,w)) z)) :
    ∃ r : X → Z, Tendsto r (𝓝 x) (𝓝 z) ∧
      (∀ᶠ y in 𝓝 x, F (y,r y) = 0) ∧
      ∀ᶠ w in 𝓝 (x,z), F w = 0 → w.2 = r w.1 := by
  have pn : ∞ ≠ (0:ℕ∞ω) := by decide
  have d : HasFDerivAt (fun w => F (x,w)) (fderiv ℝ F (x,z) ∘L .inr ℝ X Z) z := by
    have hw : HasFDerivAt (fun w => (x,w)) (.inr ℝ X Z) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
    exact (hF.differentiableAt pn).hasFDerivAt.comp z hw
  rw [d.fderiv] at hi
  have hi' : (fderiv ℝ F (x,z) ∘L .inr ℝ X Z).IsInvertible :=
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2), rfl⟩
  let r := hF.implicitFunction pn hi'
  have hx : r x = z := hF.implicitFunction_apply_self pn hi'
  have hc : ContinuousAt r x := (hF.contDiffAt_implicitFunction pn hi').continuousAt
  exact ⟨r,hx ▸ hc.tendsto,
    (hF.eventually_apply_implicitFunction pn hi').mono fun _ a => a.trans hz,
    (hF.eventually_apply_eq_iff_implicitFunction pn hi').mono fun _ a b =>
      (a.mp (b.trans hz.symm)).symm⟩

variable {G X' Y' G' T : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

variable (f : T → X → Y) (g : T → X' → Y')
    (F : T → X → X') (b : X → Y →L[ℝ] Y')
    (ρ : G' → X' → X')
    (P : OperatorPair G X Y) (Q : OperatorPair G' X' Y')
    (t : T) (x : X) (y : X')

omit [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace G'] in
/-- A zero near the germ has zero error coordinate. -/
private theorem no_error
    (hy : F t x = y)
    (hg : ContDiffAt ℝ ∞ (uncurry g) (t,y))
    (hF : ContDiffAt ℝ ∞ (uncurry F) (t,x))
    (hb : ContDiffAt ℝ ∞ b x)
    (comm : ∀ᶠ tz in 𝓝 (t,x), g tz.1 (F tz.1 tz.2) = b tz.2 (f tz.1 tz.2))
    (dg : HasFDerivAt (g t) Q.D y)
    (r : Y' →L[ℝ] Y × X') (hr : RightInverse r (Q.cokernelCone (b x))) :
    ∀ᶠ p in 𝓝 ((t,x),(0:Y')), f p.1.1 p.1.2 = (r p.2).1 →
      g p.1.1 (F p.1.1 p.1.2 - (r p.2).2) = 0 → p.2 = 0 := by
  subst y
  let e (p : (T × X) × Y') : Y' :=
    let y := F p.1.1 p.1.2
    (g p.1.1 (y - (r p.2).2) - g p.1.1 y) + b p.1.2 (r p.2).1
  have he0 (z) : e (z,0) = 0 := by simp [e]
  have hm : ContDiffAt ℝ ∞ e ((t,x),0) := by
    let pt := ((t,x),(0:Y'))
    have cF : ContDiffAt ℝ ∞ (fun p : (T × X) × Y' => F p.1.1 p.1.2) pt :=
      hF.comp pt contDiffAt_fst
    have hm₁ : ContDiffAt ℝ ∞ (uncurry g) (pt.1.1,F pt.1.1 pt.1.2 - (r pt.2).2) := by
      simpa [pt]
    have cr : ContDiffAt ℝ ∞ (fun p : (T × X) × Y' => r p.2) pt := by fun_prop
    exact ((hm₁.comp pt (contDiffAt_fst.fst.prodMk (cF.sub cr.snd))).sub
      (hg.comp pt (contDiffAt_fst.fst.prodMk cF))).add
      ((hb.comp pt contDiffAt_fst.snd).clm_apply cr.fst)
  have de : HasFDerivAt (fun z => e ((t,x),z)) (.id ℝ Y') 0 := by
    let y := F t x
    have dg' : HasFDerivAt (g t) Q.D (y - (r 0).2) := by simpa [y]
    have dr := r.hasFDerivAt (x := 0)
    have d := ((dg'.comp 0 (dr.snd.const_sub y)).sub_const (g t y)).add
      ((b x).hasFDerivAt.comp 0 dr.fst)
    refine d.congr_fderiv ?_
    ext z
    change Q.D (-(r z).2) + b x (r z).1 = z
    rw [map_neg, add_comm, ← sub_eq_add_neg, ← OperatorPair.cokernelCone_apply]
    exact hr z
  have bi : Bijective (fderiv ℝ (fun z => e ((t,x),z)) 0) := by
    rw [de.fderiv]; exact bijective_id
  obtain ⟨r0,_,_,hu⟩ := implicitWeak (he0 _) hm bi
  have hT : Tendsto (fun p : (T × X) × Y' => (p.1,(0:Y'))) (𝓝 ((t,x),0)) (𝓝 ((t,x),0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [hu, hT.eventually hu, continuousAt_fst.tendsto.eventually comm]
    with p hp hp0 he hf hg
  apply Eq.trans _ (hp0 (he0 _)).symm
  apply hp
  dsimp [e]
  rw [hg, he, hf, sub_add_cancel]

/-- Weak chart for lifting solutions and controlling all near solutions that map to them. -/
theorem inverse_germ
    (B : X →L[ℝ] G)
    (hx : f t x = 0)
    (hy : F t x = y)
    (hf : ContDiffAt ℝ ∞ (uncurry f) (t,x))
    (hg : ContDiffAt ℝ ∞ (uncurry g) (t,y))
    (hF : ContDiffAt ℝ ∞ (uncurry F) (t,x))
    (hb : ContDiffAt ℝ ∞ b x)
    (hρ : ContDiffAt ℝ ∞ (uncurry ρ) (0,y))
    (hρ0 : ρ 0 y = y)
    (hzero : ∀ᶠ q in 𝓝 t, ∀ y', g q y' = 0 → ∀ k, g q (ρ k y') = 0)
    (comm : ∀ᶠ tz in 𝓝 (t,x), g tz.1 (F tz.1 tz.2) = b tz.2 (f tz.1 tz.2))
    (hp : P.Free) (hq : Q.Free)
    (df : HasFDerivAt (f t) P.D x)
    (dg : HasFDerivAt (g t) Q.D y)
    (dρ : HasFDerivAt (fun k => ρ k y) Q.L 0)
    (hqiso : P.QuasiIso Q (fderiv ℝ (F t) x) (b x))
    (hB : P.IsLeftInverse B)
    (r : Y' →L[ℝ] Y × X') (hr : RightInverse r (Q.cokernelCone (b x))) :
    ∃ u : T × X' → X, Tendsto u (𝓝 (t,y)) (𝓝 x) ∧
      (∀ᶠ p in 𝓝 (t,y), g p.1 p.2 = 0 →
        f p.1 (u p) = 0 ∧ ∃ k, F p.1 (u p) = ρ k p.2) ∧
      ∀ᶠ p in 𝓝 ((t,y),x,(0:G')), f p.1.1 p.2.1 = 0 →
        F p.1.1 p.2.1 = ρ p.2.2 p.1.2 → B p.2.1 = B x → p.2.1 = u p.1 := by
  let ψ (p : (T × X') × X × G' × Y') :=
    let q := p.1.1
    let y' := p.1.2
    let z := p.2.1
    let k := p.2.2.1
    let e := r p.2.2.2
    (f q z - e.1, F q z - ρ k y' - e.2, B z - B x)
  let pt : (T × X') × X × G' × Y' := ((t,y),x,0,0)
  have hs : ContDiffAt ℝ ∞ ψ pt := by
    have c : ContDiffAt ℝ ∞ (fun p => (p.1.1,p.2.1)) pt := by fun_prop
    have cr : ContDiffAt ℝ ∞ (fun p => r p.2.2.2) pt := by fun_prop
    have cρ : ContDiffAt ℝ ∞ (fun p => ρ p.2.2.1 p.1.2) pt :=
      hρ.comp pt (contDiffAt_snd.snd.fst.prodMk contDiffAt_fst.snd)
    exact ((hf.comp pt c).sub cr.fst).prodMk
      ((((hF.comp pt c).sub cρ).sub cr.snd).prodMk
        ((B.contDiff.contDiffAt.comp pt contDiffAt_snd.fst).sub contDiffAt_const))
  have hd : HasFDerivAt (F t) (fderiv ℝ (F t) x) x :=
    ((hF.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by decide)).hasFDerivAt
  have hi : Bijective (fderiv ℝ (fun w => ψ ((t,y),w)) (x,0,0)) := by
    refine hqiso.bijective_cone hp hq hB hr _ ?_
    have di := hasFDerivAt_id (𝕜 := ℝ) pt.2
    have dr := r.hasFDerivAt.comp pt.2 di.snd.snd
    have dp := ((df.comp pt.2 di.fst).sub dr.fst).prodMk
      ((((hd.comp pt.2 di.fst).sub (dρ.comp pt.2 di.snd.fst)).sub dr.snd).prodMk
        ((B.hasFDerivAt.comp pt.2 di.fst).sub_const (B x)))
    exact fun z k e => DFunLike.congr_fun dp.fderiv (z,k,e)
  obtain ⟨w,hw,he,hu⟩ := implicitWeak (show ψ pt = 0 by simp [pt,ψ,hx,hy,hρ0]) hs hi
  refine ⟨fun p => (w p).1, hw.fst_nhds, ?_, ?_⟩
  · have ht : Tendsto (fun p => ((p.1,(w p).1), (w p).2.2)) (𝓝 (t,y)) (𝓝 ((t,x),0)) :=
      (continuousAt_fst.tendsto.prodMk_nhds hw.fst_nhds).prodMk_nhds hw.snd_nhds.snd_nhds
    filter_upwards [he, continuousAt_fst.tendsto.eventually hzero,
      ht.eventually (no_error f g F b Q t x y hy hg hF hb comm dg r hr)]
      with p he hzero hz hp
    have h1 : f p.1 (w p).1 = (r (w p).2.2).1 := sub_eq_zero.mp (congrArg Prod.fst he)
    have h2 : F p.1 (w p).1 - (r (w p).2.2).2 = ρ (w p).2.1 p.2 := by
      rw [← sub_eq_zero, sub_right_comm]
      exact congrArg Prod.fst (congrArg Prod.snd he)
    have z := hz h1 (by rw [h2]; exact hzero _ hp _)
    refine ⟨?_, (w p).2.1, ?_⟩
    · simpa [z] using h1
    · simpa [z] using h2
  · have ht : Tendsto (fun p => (p.1,p.2.1,p.2.2,(0:Y'))) (𝓝 ((t,y),x,(0:G'))) (𝓝 pt) :=
      continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.fst_nhds.prodMk_nhds
        (continuousAt_snd.tendsto.snd_nhds.prodMk_nhds tendsto_const_nhds))
    filter_upwards [ht.eventually hu] with p hp h1 h2 h3
    exact congrArg Prod.fst (hp (by simp [ψ, h1, h2, h3]))

end Yamabe.Degree.Naturality.PerturbationLift

end

end OAI
