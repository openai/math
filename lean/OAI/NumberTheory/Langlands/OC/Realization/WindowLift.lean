module

public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.OC.BudgetApprox

/-!
Simultaneous global lifting (`amb:local-lift`).
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {s : Scale} {B : Base} {F : LField} [AdeleBoxBound] [WinAPI]

theorem Realization.lift_finite (r : Realization s B)
    (X Y : Wire s) (g : X.space.grade = Y.space.grade)
    (S : Finset (Place F)) (width : Place F → ℝ)
    (M : ∀ v : Place F, Mat X.space Y.space v.Comp) (h : ∀ v ∈ S, (M v).AtMost 0) :
    ∃ N : Mat X.space Y.space F, N.Admissible ∧
      ∀ v ∈ S, (N.atPlace v).AtMost 0 ∧
        ∀ a b, Arith.width a b ≤ width v →
          r.win v a b X Y (N.atPlace v) = r.win v a b X Y (M v) := by
  obtain ⟨N,m,k,e⟩ := Mat.approx_finite g S M (fun _ ↦ 0) (fun v ↦ -width v) h
  refine ⟨N, k.admissible, fun v hv ↦ ?_⟩
  obtain ⟨p,q⟩ := e v hv
  have u := k.atMost v
  rw [p] at u
  exact ⟨u, fun a b w ↦ (r.win_law v a b).congr X Y g u (q.mono (neg_le_neg w))⟩

end OAI.NumberTheory.Langlands.OC
