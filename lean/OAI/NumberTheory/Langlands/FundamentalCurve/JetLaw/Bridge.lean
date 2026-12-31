module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Upper.Compare

/-!
# Bridge via high grade inequality and free mask
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith Filter

variable {R : Arith} {P : PrimePlaces R} {L} {A : R.Bundle}

/-- Representative of local probe. -/
def Probe.rep (d : ℝ) (i : PIndex P) : Probe A → Sb (P.reduceDepth i.2.1 d A.obj)
  | .cut X => P.spDepth i.2.1 d A (X i.1)
  | .mark x => (P.projDepth i.2.1 d (min d (max x 0)) A.obj).ker

theorem Probe.window_eq (γ : ReturnGerm P) (d) (x : Probe A) :
    x.window γ d = γ.cutOf (fun i => x.rep d i) := by cases x <;> rfl

namespace LowBox

open Combinatorics.Langlands

variable (e : LowBox L) (t : Tape P L) (w : ℝ)

abbrev hi := t.S e.B w

abbrev lo (i : PIndex P) := t.S (e.C i.2.1) w

abbrev thru (i : PIndex P) (Z : (A.tensor (e.hi t w)).Cut) :=
  (e.arrow (t.amplify A) w i).push (P.spDepth i.2.1 e.d (A.tensor (e.hi t w)) Z)



/-- Sent into masked feature in low box with scaled length error ≤ c. -/
def Cost (i : PIndex P) (Y : (e.lo t w i).Cut) (Z : (A.tensor (e.hi t w)).Cut) (x : Probe A) (c : ℝ) : Prop :=
  i.2.scaledGap (e.thru t w i Z)
    (lift i.2.1 e.d A (e.lo t w i) Y (x.rep e.d i)) ≤ c

variable [Ambient R] [IsDense R] [GermExactAPI] [SpCylAPI] [HighAPI]

theorem bridge (γ : ReturnGerm P) (hg : γ.Good)
    (vt : (t.amplify A).Valid)
    (Y : ∀ i, (e.lo t w i).Cut)
    (k : ℝ) (hk : ∀ᶠ i in γ.filter, (e.lo t w i).rank - rk (Y i) = k)
    {ι : Type} (r : LatExpr ι) (X : ι → (A.tensor (e.hi t w)).Cut) (D : (A.tensor (e.hi t w)).Cut)
    (z : ι → Probe A) (δ)
    (mask : ∀ x : Probe A, ∀ᶠ i in γ.filter, e.Cost t w i (Y i) D x 0)
    (leaf : ∀ j, ∀ᶠ i in γ.filter, e.Cost t w i (Y i) (X j) (z j) (k * δ)) :
    k * (colen γ e.d r z - r.cost (fun _ => δ)) ≤
      e.h * e.B.band.upper * gap ⊤ (r.eval fun j => X j ⊔ D) := by
  let H := A.tensor (e.hi t w)
  let W := Lift.joint e.d A (e.lo t w)
  let arr : ∀ i, Mor (P.depthFam e.d H.obj i) (W i) := e.arrow (t.amplify A) w
  let f : H.Cut → γ.UCut W :=
    fun Z => γ.push arr (γ.bar H e.d fun _ => Z)
  let g := Lift.map γ e.d A (e.lo t w) Y
  have b := HighAPI.bound vt e w γ

  have v : γ.Valid W := b.valid
  have u := γ.depthValid H e.d
  have l := Lift.laws γ e.d A (e.lo t w) Y hg v k hk
  have upper : Upper f (e.h * e.B.band.upper) := by
    refine ⟨?_,b.gap_push⟩
    intro X Z
    unfold f
    rw [hg.bar_sup _ (H.visible_of_dense X) (H.visible_of_dense Z)]
    exact (u.gc v arr).galois.l_sup
  have through (X : H.Cut) (x : Probe A) (c)
      (h : ∀ᶠ i in γ.filter, e.Cost t w i (Y i) X x c) :
      gap (f X) (g (x.window γ e.d)) ≤ c := by
    unfold f g ReturnGerm.bar ReturnGerm.specialize
    rw [x.window_eq, u.push_cutOf v, l.cutOf]
    exact le_of_tendsto (v.tendsto_gap ..) h
  unfold colen
  have top : g ⊤ = ⊤ := l.top
  apply upper.compare r g k l.scales.sup l.scales.inf
  · intro x
    rw [← top,mul_comm]
    exact l.scales.map_gap ..
  · intro j
    rw [upper.sup]
    have m := gap_nonpos.mp (through D _ _ (mask (z j)))
    rw [gap_eq, sup_assoc, sup_of_le_right m, ← gap_eq]
    exact through _ _ _ (leaf j)

end LowBox

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
