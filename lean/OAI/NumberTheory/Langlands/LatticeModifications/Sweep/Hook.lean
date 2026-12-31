module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Inn
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Smooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable

/-!
# Client obligations to hook effective slots to bare cables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {X Y : Inn}

/-- Conditions on bare cable. Kinematics (`Live`) and sonars separately. -/
structure Cable.Prompt (r : Schedule)
    {X Y : Dial}
    (c : Cable r.G.d X Y)
    (n : ℕ) : Prop where
  in_range : n < r.size
  fits : c.Fits r.w
  small : r.m.Small I c.a 0 (margin n)
  label : c.t = r.G.label n

/-- For the attaching step, the latch premise. -/
def Cable.Locked (r : Schedule)
    (c : Cable r.G.d X.dial Y.dial)
    (n : ℕ) (η : ℝ) : Prop :=
  (Homes (X.home (r.G.label (n+1)))).Latches
    c.α (r.z (n+1)) |((r.G.label n):ℝ)| c.r (r.k n) η

/-- Bounded creation: mass and enrollment in saturated stand. -/
def Inn.Gives (Y : Inn) (r : Schedule) (n : ℕ)
    {X : RatSlot}
    (F : X.Coef ⥤ Y.slot.Act) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ w,
      (Y.slot.P I).mass (F.obj w) ≤ M * X.Q.mass w ∧
      Y.stand r n (Y.enter.obj (F.obj w)) (M * X.Q.mass w)


/-- Match of attached step to cable.

* π is normalization in the destination (arbitrary post-move
display at right scale).
* `source` also tests the auxiliary readings around 0;
typically the activation source law.
* `square` at the actual step (S), after normalization in Y.

For preparations we can also use this (even though there we will
never attach). -/
def Hook (r : Schedule) (n : ℕ)
    (c : Cable r.G.d X.dial Y.dial)
    {F : X.slot.Coef ⥤ Y.slot.Act}
    {S : X.slot.Act ⥤ Y.slot.Act}
    (β : (X.slot.Γ (r.G.label n) ⋙ F) ⟶ S) : Prop :=
  Y.Gives r n F ∧ TriCat.Exact S ∧
  ∃ π : Y.dial.C ⟶ Y.dial.C,
    Y.dial.Shows Y.dial π c.r ∧
    (∀ u : ℚ, |(u:ℝ)| ≤ 1 → ∀ v,
      Nonempty (Y.enter.obj (F.obj ((X.slot.Γ u).obj v)) ≅
        π.obj ((tap r.G.d Y.dial.C u).obj (c.A (X.enter.obj v))))) ∧
    (∀ v, IsoArrow (Y.enter.map (β.app v))
      (π.h.map ((tap r.G.d Y.dial.C c.t).map (c.β (X.enter.obj v)))))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
