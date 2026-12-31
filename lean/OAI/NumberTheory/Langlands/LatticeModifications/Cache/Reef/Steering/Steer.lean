module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.BUP.Fleet

/-!
# Fleet ferry along probe lines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Steering
open _root_.CategoryTheory DG Filter Probe BUP

set_option autoImplicit false


variable {σ : Type} {d : σ → ℕ}
abbrev post (v : Line ℚ d) := (spec ℚ d).corner v
abbrev Ship (d : σ → ℕ) := Fleet.Ship (shape ℚ d)

abbrev swing {A B : DGCat.{0}} (x : Ship d A B)
    {v w : Line ℚ d} (k : v ⟶ w) :
    Fleet.tick x (post v) ⟶ Fleet.tick x (post w) :=
  Functor.whiskerLeft x.h ((panel ℚ d B).map k)

theorem swing_arm {v w : Line ℚ d} (k : v ⟶ w) :
    ∃ a : (shape ℚ d).edge (post v) (post w),
    ∃ h : (shape ℚ d).Arrow a,
    ∀ {A B} (x : Ship d A B), swing x k = Fleet.arm x h := by
  let P := spec ℚ d
  let C := cpx (Line ℚ d)
  obtain ⟨z,e⟩ := C.π_surjective ((cpx.ι _).map k)
  refine ⟨_,P.incl.arrow (C.arrow_single z),?_⟩
  intro A B x
  ext X
  change (P.under (x.ob X)).h.map ((cpx.ι _).map k) = _
  rw [← e,DGCat.Obj.h_map_arm]
  exact P.incl.pull_arm _ _

variable {L : Type} {W : UFrame L} {C D : L → DGCat.{0}}
  [∀ i, Stable (C i)] [∀ i, Stable (D i)]
  {K : BUP W C} {T : BUP W D}
  {x : ∀ i, Ship d (C i) (D i)} {X : Ship d K.cat T.cat}
  (f : K.Fleet T x X)

theorem turn {v w : Line ℚ d} (k : v ⟶ w) :
    Nonempty ((f.ferry (post v)).Move (f.ferry (post w))
      (fun i => swing (x i) k) (swing X k)) := by
  obtain ⟨a,h,e⟩ := swing_arm k
  simp only [e]
  exact ⟨f.steer h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Steering
