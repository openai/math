module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ShadeReservoir
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Many scalars by arithmetic limits

Embed binary streams using the sequences of their finite prefixes,
coded as distinct scalars. Differences of distinct streams become
differences of distinct prefixes eventually, hence invertible in
the limit.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup

open scoped Ac
open Cardinal Filter ArithmeticIntersections Arith

variable {R : Arith} (p : Passage UFrame.omega (fun _ => R) R)

-- The arithmetic return gives a specialization of scalar sequences.
private noncomputable def result (x : ℕ → R.k) : R.k :=
  p.unit.mor p.unit (fun i => R.kEnd (x i))

private theorem apart {x y : ℕ → R.k} (h : ∀ᶠ i in UFrame.omega.f, x i ≠ y i) :
    result p x ≠ result p y := by
  have hx : ∀ᶠ i in UFrame.omega.f, R.kEnd (x i) ≠ R.kEnd (y i) :=
    h.mono fun i => R.kEnd.injective.ne
  have mono : Mor.Monic (p.unit.mor p.unit (fun i => R.kEnd (x i) + -R.kEnd (y i))) :=
    Bridge.mor_monic _ _ (hx.mono fun i hn =>
      R.monic_of_unit (by simpa only [← sub_eq_add_neg, Ne, sub_eq_zero] using hn))
  rw [Bridge.mor_add,Bridge.mor_neg] at mono
  have hi : IsUnit (result p x + -result p y) :=
    (Mor.isUnit_iff _).mpr (R.isIso_of_monic_endo mono)
  rw [← sub_eq_add_neg] at hi
  exact sub_ne_zero.mp hi.ne_zero

include p in
public theorem many : 𝔠 ≤ #R.k := by
  let code (n : ℕ) : (Fin n → Fin 2) ↪ R.k :=
    (mk_le_aleph0.trans (aleph0_le_mk R.k)).some
  let enc (x : ℕ → Fin 2) (n : ℕ) := code n (fun i => x i.val)
  have g : Function.Injective (fun x => result p (enc x)) := by
    intro x y h
    funext i
    by_contra hn
    apply apart p _ h
    filter_upwards [UFrame.omega_le_atTop (eventually_gt_atTop i)] with n hi
    exact fun e => hn (congrFun ((code n).injective e) ⟨i,hi⟩)
  simpa using mk_le_of_injective g

public theorem haveManyScalars (h : ∀ (B : Base) [B.Valid], Reservoir B.R) :
    HaveManyScalars :=
  ⟨fun B _ => many (Reservoir.any (h B)).some⟩
