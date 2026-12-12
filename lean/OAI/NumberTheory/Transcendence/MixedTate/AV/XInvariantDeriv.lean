module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariant
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Invariant differentials and exponential curves

If a point of G on an affine scheme is evaluated along a differentiable
curve (at one parameter), with values locally in a translated exponential
chart, then its logarithmic derivative computes the evaluation of every
invariant differential.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Module Filter Topology DualNumber
open scoped DualNumber

variable {A : Type} [CommRing A] {z : ℂ}

namespace Invariant

-- As in Geo.An.Eval's proof of regAt_eval.
open AlgebraicGeometry.Sp in
private lemma fraction (x : Sp A) (a : (Sp A).Os x) :
    ∃ r t : A, IsUnit (raw t x) ∧ a * raw t x = raw r x := by
  let p : PrimeSpectrum A := x
  let B := (Spec.structureSheaf A).presheaf.stalk p
  have h (r) : raw r x = algebraMap A B r := raw_eq_germ r x
  obtain ⟨⟨r,t⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,t,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B t
  · rw [h,h]
    exact e

/-- Testing a known derivative of one regular function.
Only requires elementwise differentiability of the curve at z. -/
lemma uniqueDeriv_raw (φ : ℂ → A →+* ℂ) (q : A →+* ℂ[ε])
    (h : (red ℂ).comp q = φ z)
    (hd : ∀ a, HasDerivAt (fun y => φ y a) (q a).snd z)
    (f : (Sp A).Raw) (hf : (Sp A).RegAt (Sp.pt (φ z)).support f)
    {d : ℂ} (hd' : HasDerivAt (fun y => (Sp.pt (φ y)).eval f) d z) :
    ((Sp.pt q).eval f).snd = d := by
  have hq : (Sp.pt q).map (red ℂ) = Sp.pt (φ z) := by rw [Sp.pt_map,h]
  have hs : (Sp.pt q).support = (Sp.pt (φ z)).support := by
    rw [← hq, Scheme.pt.support_map]
  obtain ⟨a,b,u,e⟩ := fraction _ (f (Sp.pt (φ z)).support)
  have ne : φ z b ≠ 0 := by
    have hn : (Sp.pt (φ z)).eval (Sp.raw b) ≠ 0 :=
      (u.map (Sp.pt (φ z)).evalOs).ne_zero
    rwa [Sp.eval_raw, Sp.toRingHom_pt] at hn
  have mul : (Sp.pt q).eval f * q b = q a := by
    have : (Sp.pt q).eval (f * Sp.raw b) = (Sp.pt q).eval (Sp.raw a) :=
      (Sp.pt q).eval_congr (by rw [hs]; exact e)
    rwa [map_mul, Sp.eval_raw, Sp.eval_raw, Sp.toRingHom_pt] at this
  have step : d * φ z b + (Sp.pt (φ z)).eval f * (q b).snd = (q a).snd := by
    apply HasDerivAt.unique _ (hd a)
    refine (hd'.mul (hd b)).congr_of_eventuallyEq ?_
    have tc : Tendsto (fun y => Sp.pt (φ y)) (𝓝 z) (𝓝 (Sp.pt (φ z))) := by
      rw [(Sp.isEmbedding_toRingHom _).tendsto_nhds_iff, tendsto_pi_nhds]
      intro a
      simpa only [Function.comp_def, Sp.toRingHom_pt] using (hd a).continuousAt.tendsto
    have he := (hf.mul (Sp.regAt_raw b _)).eventuallyEq (Sp.regAt_raw a _) e
    filter_upwards [((Scheme.pt.continuous_support.tendsto _).comp tc).eventually he] with y hy
    simpa only [map_mul, Sp.eval_raw, Sp.toRingHom_pt] using!
      ((Sp.pt (φ y)).eval_congr hy).symm
  rw [← mul, TrivSqZeroExt.snd_mul, ← hq, Scheme.pt.eval_map, ← h] at step
  apply mul_right_cancel₀ ne
  rw [← h]
  exact add_right_cancel (step.trans (add_comm _ _)).symm

end Invariant

variable [ExpTheory] {k : Type} [Field k] {G : AGp (Sp k)}
  [Algebra k A] {s : (Sp k).pt ℂ}

theorem eval_invariant_exp_deriv
    (L : Dual k G.ratLie) (p : G.pt (Sp.pt (algebraMap k A)))
    (φ : ℂ → A →+* ℂ)
    (hs : ∀ t, (Sp.pt (algebraMap k A)).map (φ t) = s)
    (v : Ω[A⁄k] →ₛₗ[φ z] ℂ)
    (hv : ∀ a, HasDerivAt (fun t => φ t a) (v (KaehlerDifferential.D k A a)) z)
    {l : ℂ → G.Lie s} {w : G.Lie s} (hl : HasDerivAt l w z)
    (b : G.pt s)
    (hp : ∀ᶠ t in 𝓝 z, G.map (φ t) (hs t) p = b + G.exp s (l t)) :
    v (invariant L p) = extendDual s L w := by
  let x := G.map (φ z) (hs z) p
  let q := Invariant.tangent v
  have hq : (Sp.pt (algebraMap k A)).map q = thick s :=
    (Invariant.tangent_s v).trans (congrArg thick (hs z))
  rw [eval_invariant L p v q hq (fun _ => rfl)]
  apply congrArg (extendDual s L)
  apply (translate x).injective
  refine Scheme.Hom.Tangent.ext_regAt fun f hf => ?_
  have hx : G.redDual s (G.map q hq p) = x := by rw [redDual,map_map]; rfl
  have he := eval_liftDual_add x (G.dlog s (G.map q hq p)) f
  rw [dualPt_dlog, hx, add_sub_cancel, val_map,
    show p.val.map q = p.val.hom.pt (Sp.pt q) from rfl, Scheme.pt.eval_pt] at he
  refine (congrArg TrivSqZeroExt.snd he).symm.trans ?_
  apply Invariant.uniqueDeriv_raw φ q (RingHom.ext fun _ => rfl) hv
  · apply Scheme.RegAt.map
    rw [← Scheme.pt.support_pt,
      show p.val.hom.pt (Sp.pt (φ z)) = x.val from (val_map ..).symm]
    exact hf
  have deriv := ExpTheory.deriv_add_exp x f hf
  rw [← sub_self (l z)] at deriv
  apply (deriv.comp_hasDerivAt z (hl.sub_const (l z))).congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  have hx' : x = _ := hp.self_of_nhds
  rw [← Scheme.pt.eval_pt,
    show p.val.hom.pt (Sp.pt (φ t)) = (G.map (φ t) (hs t) p).val from (val_map ..).symm,
    ht, hx', Function.comp_apply, map_sub, add_assoc, add_sub_cancel]

end OAI.NumberTheory.Transcendence.AGp
