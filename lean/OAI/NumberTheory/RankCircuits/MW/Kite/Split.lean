/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Basic
public import OAI.NumberTheory.RankCircuits.Flags.Move

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Levy

/-- Test a layer inequality at precision s. It suffices to know a uniform
upper bound for the defect and to test on affordable cuts for an auxiliary
levy. -/
theorem test_le (H : Levy V) {X : V.Flag} {r} {s : G.R} (hx : X.box r)
    (pos : 0 ≤ r) (m : r ≼ₐ[s.val] 1)
    (cheap : H.cost X ≼ₐ[s] 1)
    (f : V.Sub → G.R)
    (bot : f ⊥ = 0)
    (top : f ⊤ = 0)
    (test : ∀ U, max (f U) 0 ≼ₐ[s] 1 ∧ (H.rate U ≼ₐ[s] 1 → f U ≤ₐ[s] 0))
    (lf : Legal f := by legal) :
    X.lift f ≤ₐ[s] 0 := by
  by_contra fail
  let w := X.lift f / (1+2*H.cost X)
  have p : 0 < w ∧ (1:G.R) ≼ₐ[s] w := by
    unfold w; trop only [cheap,fail,H.nonneg X]
  suffices X.lift f ≤ₐ[s] w * H.cost X by
    have : w + 2*(w * H.cost X) = X.lift f := by cash only [H.nonneg X] unfold [w]
    trop [H.nonneg X]
  have up (U) : f U ≤ₐ[s] w * H.rate U := by
    trop only [p,test U,H.nn U]

  generalize w = v at up ⊢
  unfold cost; layer x
  rw [Flag.cut_zero]
  rcases le_or_gt x (-r) with e|e
  · left; simp [hx.low e,show x ≤ 0 by cash]
  rcases le_or_gt x r with d|d
  · right; refine ⟨?_,by trop only [e,d,m]⟩
    split <;> simp [top,bot] <;> exact up _
  · left; simp [hx.high d,show ¬ x ≤ 0 by cash]

/-- Normalized leakage on flags. -/
def loss (f : V ⟶ₕ V) : Levy V where
  rate U := (f.image U).leak U / V.dim
  legal_rate := by legal
  nn U := div_nonneg (Sub.leak_nonneg ..) V.dim_nonneg
  bot := by simp
  top := by simp [Sub.leak]

theorem loss_cost (f : V ⟶ₕ V) (X : V.Flag) :
    (loss f).cost X = X.leak f X / V.dim := by
  unfold cost; layer x
  rw [Flag.cut_zero]; split
  · rw [top,sub_zero];rfl
  · rw [bot,sub_zero];rfl

end Levy

namespace Split
variable (a b : V.Aut)

def up (X : V.Flag) := b.move X ⊔ a.move X
def down (X : V.Flag) := b.symm.move X ⊓ a.symm.move X
def ratio := a⁻¹ * b

@[legal] theorem legal_up : Legal (@up G _ C V) := by unfold up; legal
@[legal] theorem legal_down : Legal (@down G _ C V) := by unfold down; legal
@[legal] theorem legal_ratio : Legal (@ratio G _ C V) := by unfold ratio; legal

variable {X : V.Flag}
theorem up_box {r} (hx : X.box r) : (up a b X).box r :=
  (hx.move b).sup (hx.move a)

theorem down_box {r} (hx : X.box r) : (down a b X).box r :=
  (hx.move b.symm).inf (hx.move a.symm)

theorem ratio_id : a.hom.comp (ratio a b).hom = b.hom := by
  have h : a * ratio a b = b := by simp [ratio]
  exact congrArg Iso.hom h

end Split
end OAI.NumberTheory.RankCircuits.MW
