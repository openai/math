module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Device
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCall
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallCompare

/-!
# Devices and call inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable {κ : Type*} [Fintype κ] [Nonempty κ]
open scoped BigOperators

lemma BS.roof_prop (X : κ → BS A) {P : BS A → Prop}
    (sup : ∀ F G, P F → P G → P (F ⊔ G))
    (h : ∀ j, P (X j)) : P (roof X) := by
  suffices ∀ s : Finset κ, ∀ e : s.Nonempty, P (s.sup' e X) from this _ _
  intro s e
  induction e using Finset.Nonempty.cons_induction with
  | singleton => simpa using h _
  | cons _ _ _ n ih =>
    rw [Finset.sup'_cons n]
    exact sup _ _ (h _) ih

def Fleet.roof (Y : κ → Fleet rel A) : Fleet rel A where
  atI i := BS.roof (fun j => Y j i)
  free i := BS.roof_prop _ (fun _ _ => BS.Free.sup) (fun j => (Y j).free i)
  simple i := BS.roof_prop _ (fun _ _ => BS.Simple.sup) (fun j => (Y j).simple i)
  respects i k h := congrArg BS.roof (funext fun j => (Y j).respects i k h)

namespace Device
variable [NeutralTensor R] [Fintype ι] (d : Device R rel)

lemma call (X Y : Fleet rel A) (t : ℝ) :
    (d.put X).call (d.put Y) t ≤ 𝔼 i, (X i).call (Y i) t := by
  unfold BS.call
  rw [← put_addConst, put_mean, Finset.expect_sub_distrib]
  refine sub_le_sub ?_ le_rfl
  refine le_trans ?_ (d.put_mean (X.addConst t ⊔ Y)).le
  exact BS.mean_mono (sup_le (d.put_mono fun _ => le_sup_left) (d.put_mono fun _ => le_sup_right))

lemma d_sq (X Y : Fleet rel A) :
    (d.put X).d (d.put Y) ^ 2 ≤ 𝔼 i, (X i).d (Y i) ^ 2 :=
  BS.d_sq_le_of_call (d.call X Y) (d.call Y X)

lemma call_roof (X : Fleet rel A) (Y : κ → Fleet rel A) (t : ℝ) :
    (d.put X).call (BS.roof (fun j => d.put (Y j))) t ≤
      𝔼 i, (X i).call (BS.roof (fun j => Y j i)) t := by
  refine le_trans ?_ (d.call X (Fleet.roof Y) t)
  refine BS.call_mono _ (BS.roof_le.mpr ?_) _
  exact fun j => d.put_mono fun i => BS.le_roof (fun j => Y j i) j

end Device
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
