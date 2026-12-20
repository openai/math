module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusModels
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Frobenius and cycle classes
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open EffectivePlaces

variable {k E : Type} [Field k] [Field E]
variable {H : Coh.{u} k E} {c : H.C1} (T : H.BundleFormula c SP)
variable {X : SchFT k}
include T

lemma BundleFormula.c_pow (hx : SP X) (L : X.X.Line) (m : ℕ) :
    c X (L ^ m) = (m : E) • c X L := by
  induction m with
  | zero =>
    rw [_root_.pow_zero, Nat.cast_zero, zero_smul]
    exact add_right_cancel (by rw [← T.mul hx, one_mul, zero_add] :
      c X 1 + c X L = 0 + c X L)
  | succ m ih =>
    rw [_root_.pow_succ, T.mul hx, ih, Nat.cast_succ, add_smul, one_smul]

variable {p n : ℕ} [Fact p.Prime] [CharP k p] (h : PowId k p n)

lemma BundleFormula.pull_ffFrob_c (hx : SP X) (L : X.X.Line) :
    H.pull (ffFrob X h) 2 (c X L) = ((p^n : ℕ) : E) • c X L := by
  rw [T.pull hx hx, ← T.c_pow hx]
  exact congrArg _ (Scheme.iterateFrobenius_lineMap ..)

variable [CharZero E] [CompareChern.{u,u}]

lemma BundleFormula.pull_ffFrob_ch (hx : SP X) (r : ℕ) (x : K0 X.X) :
    H.pull (ffFrob X h) (2*r) (H.ch c X r x) =
      (((p^n : ℕ) : E)^r) • H.ch c X r x := by
  let q := ((p^n : ℕ) : E)
  have nq : q^r ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero))
  let g (Y : SchFT k) := (q^r)⁻¹ • H.pull (ffFrob Y h) (2*r)
  suffices ComparesPowers c c X (𝟙 X.X) (𝟙 X.X) r (g X).toAddMonoidHom by
    have e := CompareChern.ch this hx.sqp.2 T.splitting T.splitting hx hx x
    rw [K0.pull_id] at e
    exact (inv_smul_eq_iff₀ nq).mp e
  intro Y a _ _
  have hy := T.splitting.stable hx a
  have sq : IsPullback a.hom (𝟙 _) (𝟙 _) a.hom := .of_vert_isIso ⟨by simp⟩
  refine ⟨Y,a,𝟙 _,Y,a,𝟙 _,(g Y).toAddMonoidHom,sq,sq,?_,?_⟩
  · intro x
    have e := congrArg (fun f => H.pull f (2*r) x) (ffFrob_naturality a h)
    rw [T.pull_comp hy hx hx, T.pull_comp hy hy hx] at e
    simp only [LinearMap.comp_apply] at e
    change (q^r)⁻¹ • H.pull _ _ _ = H.pull _ _ ((q^r)⁻¹ • H.pull _ _ _)
    rw [map_smul, e]
  · intro L
    change (q^r)⁻¹ • H.pull (ffFrob Y h) _ _ = _
    rw [inv_smul_eq_iff₀ nq, T.pull_pow hy hy, T.pull_ffFrob_c h hy]
    apply H.incl_injective
    rw [incl_pow, map_smul, map_smul, incl_pow]
    exact smul_pow ..

lemma BundleFormula.pull_ffFrob_cycle (hx : SP X) (r : ℕ) (Z : X.Cycles r) :
    H.pull (ffFrob X h) (2*r) (H.cycle c X r Z) =
      (((p^n : ℕ) : E)^r) • H.cycle c X r Z :=
  T.pull_ffFrob_ch h hx r _

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
