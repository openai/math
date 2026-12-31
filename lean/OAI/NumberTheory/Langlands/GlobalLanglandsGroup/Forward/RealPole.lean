module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Poles
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
public import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
public import OAI.NumberTheory.Langlands.TimeDefs

import OAI.NumberTheory.Langlands.EulerData.HasContinuation.RightOrder
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.EulerData.Algebra

/-! Pole multiplicity at a real boundary point; application of Rankin
self-pole bound. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open _root_.Filter HasTime
open scoped ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K]

/-- Some product matching r with absolute Euler convergence for Re > d+1
and pole order m at d+1. -/
def RealPole (r : ZF K ι → Multiset ℂ) (d : ℝ) (m : ℕ) : Prop :=
  ∃ D : EulerData F, (∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, D.roots v = r f) ∧
    D.HasContinuation ∧ D.HasGrowth d ∧ D.L.ord (d + 1) = -(m : ℤ)

namespace RealPole

open Extensions

variable {r s : ZF K ι → Multiset ℂ} {d : ℝ} {m n : ℕ}

theorem add (h : RealPole r d m) (k : RealPole s d n) :
    RealPole (r + s) d (m+n) := by
  obtain ⟨D,h,c,g,o⟩ := h
  obtain ⟨E,k,c',g',o'⟩ := k
  refine ⟨D * E, ?_, c.mul c', g.mul g', ?_⟩
  · filter_upwards [h,k] with v h k f hf
    simp [h f hf, k f hf]
  · rw [c.L_mul c', MerUnits.ord_mul, o, o', Nat.cast_add, neg_add]

theorem of_unitary (x : URep.Class (ZF K ι)) (h : Poles K ι) :
    RealPole x.roots 0 (URep.Class.homDim 1 x) := by
  obtain ⟨D,k,t,c,o⟩ := h x
  exact ⟨D,k,c,t.growth,by simpa using o⟩

theorem raise (h : RealPole r d m) {e} (he : d < e) :
    RealPole r e 0 := by
  obtain ⟨D,h,c,g,-⟩ := h
  refine ⟨D,h,c,g.mono he.le,?_⟩
  simpa using c.ord_L (s := (e : ℂ) + 1) g (by simpa)

theorem shift (h : RealPole r 0 m) (a : ℝ) :
    RealPole (fun z ↦ (r z).map (Complex.exp (a * (time z : ℂ)) * ·)) a m := by
  obtain ⟨D,h,c,g,o⟩ := h
  refine ⟨D.translate (-a), ?_, c.translate _, by simpa using g.translate (-(a : ℂ)), ?_⟩
  · filter_upwards [h] with v h z hz
    have hv := v.q_pos
    have ht : time z = _ := hz.1
    rw [EulerData.roots_translate, neg_neg, Complex.cpow_def_of_ne_zero
        (show (v.q : ℂ) ≠ 0 by exact_mod_cast hv.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity),
      h z hz, ht, mul_comm _ (a : ℂ)]
  · rw [c.L_translate, MerUnits.ord_translate]
    convert o using 2
    push_cast; ring

theorem bound [HasFlath] [Satake.Law] [RS.FiniteUpper F] (h : RealPole r d m)
    [NeZero n] (π : UCusp F n)
    (e : ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v,
      r f = (π.satake v).tensor ((π.satake v).map conj))
    (hd : 0 ≤ d) : m ≤ if d = 0 then 1 else 0 := by
  obtain ⟨D,h,c,g,o⟩ := h
  have L := RS.FiniteUpper.law π π.dual
  have ae : ∀ᶠ v in cofinite, (π.pair π.dual).roots v = D.roots v := by
    filter_upwards [h, e, π.eventually_spherical, π.dual.eventually_spherical]
      with v h e hv hv'
    obtain ⟨f,hf⟩ := nonempty_frobs K ι v
    rw [h f hf, e f hf, L.roots v hv hv', π.satake_dual hv]
    exact congrArg _ hv.laws.unitary.symm
  have b := le_trans (L.bound (d+1) (by linarith))
    (L.continuation.ord_le_of_cofinite c g (by simp) ae)
  push_cast at b
  rw [o] at b
  split_ifs at b ⊢ <;> grind only

end RealPole
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
