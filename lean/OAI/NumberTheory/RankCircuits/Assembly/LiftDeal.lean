module

public import OAI.NumberTheory.RankCircuits.Assembly.Null
public import OAI.NumberTheory.RankCircuits.Assembly.Grab

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param St

variable {g : Scale} {A : Arena g} {V : A.Obj} {F : Type*}
variable {B : Bench V F} {W : Param → V.Pt} {r : ℝ}

/-- The d₁ estimate for obtaining a Low witness. `Z` is the transported
diagonal point (more precisely, the transported inexpensive representative
of that sheet point). -/
theorem Bench.liftDeal (p q : Param) (s : Sheet r W) {k R C : ℝ} (hk : 0 < k)
    (Ref Z : V.Pt)
    (hRef : Ref.d (W p) ≺ 1) (gap : Capped (Z.gap (W q) (2*g.ofReal k)) R)
    {w : F} (hw : B.test w) (dw : (B.pt w).d₁ (Ref.grab Z (g.ofReal k)) ≺ 1)
    (cw : Capped (B.cost w) C) :
    B.Deal (W q) (R + ρ r p q ^ 2 / k) C := by
  have d : HasSt (Ref.d (W q)) (ρ r p q) := (s p q).of_approx
    (by trop [Ref.d_triangle (W p) (W q),(W p).d_triangle Ref (W q),Ref.d_comm (W p)])
  have b := Capped.st ((d.pow 2).div (.ofReal _ _) hk.ne')
  shadow_part g.R at hk
  refine ⟨w,hw,(gap.add b).down ?_,cw⟩
  have l := Ref.miss₁_grab (W q) _ hk.le
  rw [mul_comm] at l
  have e := (le_div_iff₀ hk).mpr l
  trop [Z.d₁_grab_gap (W q) Ref _ hk.le,
    (B.pt w).d₁_triangle (Ref.grab Z (g.ofReal k)) (W q),
    (Ref.grab Z (g.ofReal k)).d₁_triangle (Ref.grab (W q) (g.ofReal k)) (W q)]
