module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Primitive
public import OAI.NumberTheory.RankCircuits.XL.Classic.Action
public import OAI.NumberTheory.RankCircuits.XL.Auto.Line
import Mathlib.NumberTheory.ModularForms.NormTrace

/-! Periods, via evaluating differences of primitives at cusps.
For cusp Tones, the periods determine the form. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

open Filter Topology
open scoped Manifold OnePoint

namespace Tone
variable {f : Tone}

theorem Primit.pull {F : ℍ → ℂ} (h : Primit f F) (g : QG) :
    Primit (g⁻¹ • f) (fun z => F (arch g • z)) := by
  intro z
  have inner := (hasStrictDerivAt_smul (g := arch g) (arch_pos g) z).hasDerivAt
  have d := (h (arch g • ofComplex z)).comp (z : ℂ) inner
  simp only [Function.comp_def, ofComplex_apply] at d
  rw [val_inv_smul, rat_slash_apply (rational_pos g), ← arch_apply]
  change HasDerivAt _ (f.val (arch g • z) * ((arch g).det.val / _)) _ at d
  rw [arch_apply, toReal_det, Complex.ofReal_ratCast, mul_div, ← arch_apply] at d
  rw [show (2:ℤ)-1 = 1 by rfl, zpow_one, zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  exact d

def mark (f : Tone) (g : QG) :=
  f.prim (arch g • UpperHalfPlane.I) - (g⁻¹ • f).prim UpperHalfPlane.I

def edge (f : Tone) (x : P) : ℂ :=
  mark f (sgQ (exists_sgQ_infty x).choose)

namespace Cusp

theorem mark_shift (hf : f.Cusp) (g : QG) (z : ℍ) :
    f.prim (arch g • z) = mark f g + (g⁻¹ • f).prim z := by
  obtain ⟨a,ha⟩ := (hf.prim_spec.1.pull g).const (hf.move _).prim_spec.1
  rw [ha, mark, ha, add_sub_cancel_right]

theorem mark_mul (hf : f.Cusp) (g h : QG) :
    mark f (g * h) = mark f g + mark (g⁻¹ • f) h := by
  rw [mark, map_mul, mul_smul, hf.mark_shift, (hf.move _).mark_shift, mul_inv_rev, mul_smul,
    ← add_assoc, add_sub_cancel_right]

theorem mark_infty (hf : f.Cusp) {g : QG} (h : g • (∞ : P) = ∞) : mark f g = 0 := by
  have hc : (arch g).val 1 0 = 0 := by
    rw [arch_apply, toReal_apply, rational_val]; simp [(g.smul_infty_eq).mp h]
  have h0 := hf.prim_spec.2.comp (tendsto_smul_atImInfty hc)
  have h1 := ((hf.move g⁻¹).prim_spec.2.const_add (mark f g))
  rw [add_zero] at h1
  exact tendsto_nhds_unique h1 (h0.congr (hf.mark_shift g))

theorem edge_mark (hf : f.Cusp) (g : QG) : edge f (g • ∞) = mark f g := by
  generalize hx : g • (∞ : P) = x
  let h := sgQ (exists_sgQ_infty x).choose
  change mark f h = _
  have k : (g⁻¹ * h) • (∞ : P) = ∞ := by
    rw [mul_smul, inv_smul_eq_iff, hx]
    exact (exists_sgQ_infty x).choose_spec
  rw [← mul_inv_cancel_left g h, hf.mark_mul, (hf.move _).mark_infty k, add_zero]

theorem edge_infty (hf : f.Cusp) : edge f ∞ = 0 := by
  rw [← one_smul QG (∞ : P), hf.edge_mark, hf.mark_infty (one_smul ..)]

theorem edge_move (hf : f.Cusp) (g : QG) (x : P) :
    edge f (g • x) = edge f (g • ∞) + edge (g⁻¹ • f) x := by
  obtain ⟨γ, rfl⟩ := exists_sgQ_infty x
  rw [← mul_smul, hf.edge_mark, hf.edge_mark, (hf.move _).edge_mark, hf.mark_mul]

theorem edge_add {t : Tone} (hf : f.Cusp) (ht : t.Cusp) : edge (f+t) = edge f + edge t := by
  ext x
  simp only [Pi.add_apply, edge, mark, smul_add,
    hf.prim_add ht, (hf.move _).prim_add (ht.move _)]
  abel

theorem edge_smul (hf : f.Cusp) (c : ℂ) : edge (c • f) = c • edge f := by
  ext x
  simp only [Pi.smul_apply, edge, mark, smul_comm _ c f, hf.prim_smul, (hf.move _).prim_smul,
    smul_sub]

theorem eq_zero (hf : f.Cusp) (he : edge f = 0) : f = 0 := by
  obtain ⟨N,hN,hi⟩ := f.level
  have hs (γ : SG) :
      f.prim ∣[(0:ℤ)] γ = ((sgQ γ)⁻¹ • f).prim := by
    rw [← slash_qsl, ← rational_sgQ]
    ext z
    rw [rat_slash_apply (rational_pos _), ← arch_apply, hf.mark_shift,
      ← hf.edge_mark, he, rational_sgQ, qsl_det]
    simp
  have hinv : InvAt 0 Γ(N) f.prim := by
    intro γ hγ
    have e : (sgQ γ)⁻¹ • f = f := inv_smul_eq_iff.mpr (((f.at_iff).mp hi) γ hγ).symm
    rw [hs, e]
  have hmd : MDiff f.prim := fun z => mdifferentiableAt_iff.mpr <|
    (hf.prim_spec.1 z).differentiableAt
  have hb : Bounded 0 f.prim := by
    intro γ
    rw [hs]
    exact IsZeroAtImInfty.isBoundedAtImInfty (hf.move _).prim_spec.2
  obtain ⟨c,hc⟩ := (bundle hinv hmd hb).eq_const_of_weight_zero
  change f.prim = Function.const ℍ c at hc
  apply val_inj
  rw [map_zero]
  funext z
  have d := hf.prim_spec.1 z
  rw [hc] at d
  exact d.unique (hasDerivAt_const _ c)

end Cusp

theorem exists_etudes : ∃ L : Tone →ₗ[ℂ] (P → ℂ), ∀ f : Tone, f.Cusp → L f = edge f := by
  let l : cuspSpace →ₗ[ℂ] (P → ℂ) := {
    toFun := fun f => edge f
    map_add' := fun x y => Cusp.edge_add x.2 y.2
    map_smul' := fun a x => Cusp.edge_smul x.2 a }
  obtain ⟨L,h⟩ := l.exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun h ⟨f,hf⟩⟩

/-- Primitive evaluation at cusps. Arbitrary linear extension off cusp forms. -/
def etudes : Tone →ₗ[ℂ] (P → ℂ) := exists_etudes.choose

theorem Cusp.etudes_eq (hf : f.Cusp) : etudes f = edge f := exists_etudes.choose_spec f hf

end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
