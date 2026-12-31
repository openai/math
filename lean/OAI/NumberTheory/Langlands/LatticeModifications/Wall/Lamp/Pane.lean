module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Allocation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim

/-!
# Palette test at the window of a measurement as issued
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Ordnance

namespace Lamp

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {q : Eon} {a : ℕ} {h : q.Valid S a} {i : R.I}
  {X : A.Cell (h.layer i Unit)} {Y : A.Rig} {B : R.Alg}

/-- The palette map used at this leg, through the very activated model arrow. -/
abbrev pane (leg : X.Arrow Y.cell) : Y.M.special.space ⟶ (h.reed i Unit).Y :=
  leg.special.map ≫ X.M.special.map ≫ (h.reed i Unit).openDry

theorem pane_eq [ReelBase R] {σ : Type} (dial : Dial S σ) (leg : X.Arrow Y.cell) :
    pane leg = leg.special.map ≫ ((homePost A dial h i Unit).win X).f := rfl

theorem pane_app (leg : X.Arrow Y.cell) (y : Y.M.special.space B) :
    (pane leg).app y =
      (h.reed i Unit).dry (leg.layer.sp.app (Y.M.special.map.app y)) := by
  unfold pane
  rw [← Category.assoc, leg.special.over]
  rfl

theorem pane_base (leg : X.Arrow Y.cell) (y : Y.M.special.space B) :
    (h.reed i Unit).base.app ((pane leg).app y) =
      (S.forget leg.layer.le).app (Y.O.spBase.app (Y.M.special.map.app y)) := by
  rw [pane_app, Reed.dry_over]
  exact leg.layer.base _

/-- At any Reading, the palette point reached by this leg is exactly
the specified scan (general color assignment, including coin tests). -/
theorem pane_scan {p : Scan A.D (h.reed i Unit)}
    {leg : X.Arrow Y.cell} (turns : Turns p leg)
    [PerfectRing B R.p] {y : Y.M.special.space B}
    {x : Inspector S B} {d : A.D.Stone}
    (reads : Y.M.special.map.app y = Y.r.pick x d) :
    (pane leg).app y = p.pick x d := by
  rw [pane_app, reads]
  exact turns x d

/-- Decorations in the pane problem exactly use the auxiliary coordinates
of a reading badge. Does not require `Turns` or any assumption on
labels—raw agreement already over the Atlas. -/
theorem pane_decoration
    (leg : X.Arrow Y.cell) [PerfectRing B R.p]
    {y : Y.M.special.space B} {b : Badge S B}
    (e : Y.O.spBase.app (Y.M.special.map.app y) = (S.forget le_top).app b.data) :
    (h.decoration i).app ((pane leg).app y) = b.pole.2 := by
  unfold Eon.Valid.decoration
  rw [comp_app, pane_base, e, Shape.forget_forget]
  exact congrArg Prod.snd (b.front_slip (t := q.t) h.fits).symm

variable [ReelBase R] [Subsingleton R.I] [AllocationLaw R]
  {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]

/-- At an activated coin leg, over any specified reading badge and label,
a branch is picked iff it is of this sector and has nonempty contributors.
Pair with `AllocationLaw.coset`. -/
theorem pane_picked
    {V : Subgroup R.JAll} (le : V ≤ R.keystone q.t)
    {c : Set A.D.D} (coin : A.D.plaques.Coin V (R.border a) c) {δ : ℤ}
    {leg : X.Arrow Y.cell} (turns : Turns (h.part i c δ) leg)
    {y : Y.M.special.space (CommAlgCat.of R.k K)}
    {b : Badge S (CommAlgCat.of R.k K)} {d : A.D.Stone}
    (reads : Y.M.special.map.app y = Y.r.pick b.inspector d)
    (z : h.piece i _) :
    palette.Picked ((pane leg).app y) z () ↔
      (h.partMark i c b z d).Nonempty ∧ h.sector i (point z ⊥) = δ := by
  rw [pane_scan turns reads]
  exact AllocationLaw.picked h i le coin b d z δ

/-- Exhaustiveness. Above any full frame, for any compatible branch z at
y in the activated window problem (see also `pane_base`), one can find
both a badge on that frame naming z and a label reading y.
Combine with existence of a full frame over the finite one. -/
theorem pane_name {leg : X.Arrow Y.cell}
    (y : Y.M.special.space (CommAlgCat.of R.k K))
    {x : S.atlas ⊤ (CommAlgCat.of R.k K)}
    (lift : (S.forget le_top).app x = Y.O.spBase.app (Y.M.special.map.app y))
    (z : h.piece i _)
    (e : (h.reed i Unit).base.app ((pane leg).app y) = (h.project i).app z) :
    ∃ b d, h.Named i b z ∧ b.data = x ∧
      Y.M.special.map.app y = Y.r.pick b.inspector d := by
  rw [pane_base, ← lift, Shape.forget_forget] at e
  obtain ⟨b, name, xb⟩ := AllocationLaw.name h i x z e
  subst x
  obtain ⟨d, r⟩ := Y.r.surj b.inspector _ lift.symm
  exact ⟨b,d,name,rfl,r.symm⟩

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
