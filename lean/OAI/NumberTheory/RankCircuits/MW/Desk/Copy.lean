/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Desk.Frame
public import OAI.NumberTheory.RankCircuits.Square.WC.PolePi
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [C.Compact]
variable {t : Roof G} {W : Curve C H t} [W.Graded]
variable {X Y Z : C.Obj}

namespace Desk
open scoped Bounds
variable {D : Desk W}

namespace Label
open Tally

variable [W.HasPi] (A : D.Label X)
variable (I : NSA.Obj.{0}) [G.Small I] [t.r.Small I]

def copies : D.Label (Πₕ _ : I, X) :=
  ⟨_, A.a.copow I, .refl _⟩

theorem cost_copies (small : G.res (hcard I) ≼ₐ[D.r] 1)
    (z : A.deg ⊤ =ₐ[D.r] 0) : (A.copies I).deg ⊤ =ₐ[D.r] 0 := by
  simp only [deg,Hom.image_top,Iso.range_eq,Bundle.d_top] at z ⊢
  refine AlmostEq.trans (D.scale_eq (Bundle.vol_pi (fun _ : I => A.a) D.k)) ?_
  focus_sum; intro; exact z


theorem flow_copies (small : G.res (hcard I) ≼ₐ[D.r] 1)
    (h : A.frame = .refl _)
    (B : D.Label Y) (f : (Πₕ _ : I, X) ⟶ₕ Y)
    (le : ∀ i, A.Flow B (f.comp (Hom.single (fun _ : I => X) i))) :
    (A.copies I).Flow B f := by
  refine AlmostLE.trans
    (D.scale_le (B.a.pole_cocoords (fun _ : I => A.a) ((A.copies I).dress B f))) ?_
  focus_sum
  intro i
  rw [← A.dress_eq B (f.comp (Hom.single (fun _ : I => X) i))
    (((A.copies I).dress B f).comp (Hom.single (fun _ : I => X) i)) ?_]
  · exact le i
  · have e : (A.copies I).frame = .refl _ := rfl
    simp [e,h]

end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
