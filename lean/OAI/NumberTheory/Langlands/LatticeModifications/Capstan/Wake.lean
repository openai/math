module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Shoulder
public import OAI.NumberTheory.Langlands.Calibration.SwayAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.SpanEarn
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# A sway respecting previous supports

The tariff in the Kneeboard assembly can track both the support
required on each side of the current split and preservation of every
footprint. We only need thick support and may thus make this tariff
constant in `k`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capstan

open _root_.CategoryTheory Limits DG Calibration Collapse Kneeboard

open DGCat Device

/-- Thick classes as constant-in-`k` tariffs. -/
private def constant {C : DGCat.{0}} [Stable C] {p : C.triCat → Prop}
    (h : C.triCat.Thick p) : Kneeboard.Tariff C where
  pays _ := p
  zero _ := h.zero
  raised x _ := x
  combine {X Y} _ _ f g i j x y r :=
    h.retract ⟨biprod.lift f g, biprod.desc i j, by simpa⟩
      (h.mid (C.triCat.biprod_tri X Y).ext x y)
  shift n _ X := by
    have e := (C.shift X n).tri_iso.some
    refine Iff.trans ⟨h.via_iso e, h.via_iso e.symm⟩ ?_
    clear e
    exact TriCat.shift_ind (p := fun n => p (C.triCat.shift X n) ↔ p X)
      (by simp) (fun n => by rw [h.susp (C.triCat.susp_shift X n)]) n
  triangle t := h.mid (show C.triCat.ext _ _ _ from ⟨_, _, t⟩)

private lemma both {C : TriCat.{0}} {p q : C → Prop} (h : C.Thick p) (k : C.Thick q) :
    C.Thick (fun X => p X ∧ q X) where
  toStable := h.toStable.and k.toStable
  retract r y := ⟨h.retract r y.1, k.retract r y.2⟩

namespace Wheel

variable {d : Desk} {C D : DGCat.{0}} [Stable C] [Stable D]
    (W : Wheel d C D)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {P : Price C.triCat} {Q : Price D.triCat}
    {S : ActionA C.triCat.ac N}

/-- Preservation of all footprints. -/
@[expose] public def Keeps (X Y : C.triCat) : Prop :=
  ∀ x, W.zone x X → W.zone x Y

@[expose] public def Lands (x : d.E) (X Y : C.triCat) : Prop :=
  W.zone x Y ∧ W.Keeps X Y

private lemma viaShift {X Y : C.Obj} {n}
    (o : Offset D.triCat (W.L.obj Y) (W.L.obj X) n) :
    W.Keeps X Y := by
  rintro x ⟨k, hk, t⟩
  exact ⟨k, hk, (kill_isoShift _ o).mpr t⟩

private def rate (x : d.E) : Kneeboard.Tariff (C ⇉ C) :=
  constant (p := fun F => ∀ X, W.Lands x X (F.ob X)) (by
    refine TriCat.thick_forall (fun X => TriCat.Thick.comap ?_ (vertE X).exact)
    exact both (W.thick x) (TriCat.thick_forall (fun e =>
      TriCat.thick_forall (fun _ => W.thick e))))

variable {B : Device (C ⇉ C)} {u v : B.Cell} {x y : d.E}

/-- A lap edge preserves in its target if the source does;
its cone lands on the corresponding footprint as well. -/
private lemma edge {f : u.X ⟶ v.X} (t : Tack (W.a (W.k • x)) u v f)
    (ok : ∀ X, W.Keeps X (u.X.ob X)) :
    (∀ X, W.Keeps X (v.X.ob X)) ∧ (W.rate x).Cost 2 f := by
  have ok' (X) : W.Keeps X (v.X.ob X) := by
    obtain ⟨i, _⟩ := t.2 X
    exact fun e h => (W.thick e).via_iso i.symm (W.twist _ (ok X e h))
  refine ⟨ok', ?_⟩
  intro F g tri X
  exact ⟨W.reduce ⟨2, by decide, t.cost W.law (W.backs _) tri X⟩,
    fun e h => (W.thick e).right ⟨_, _, (vertE X).exact tri⟩ (ok X e h) (ok' X e h)⟩

private lemma blazon (flat : ∀ X, Nonempty (W.L.obj (u.X.ob X) ≅ W.L.obj X))
    (lap : Lap (W.a (W.k • x)) (W.a (W.k • y)) u v) :
    Blazon (W.rate x) (W.rate y) 2 ((u.post 1).pair v) := by
  have ok (X) : W.Keeps X (u.X.ob X) := by
    apply W.viaShift (n := 0)
    rw [Offset, TriCat.shift_zero]
    exact flat X
  constructor
  · obtain ⟨_, _, _, h, i, z⟩ := lap.ef
    obtain ⟨a, c⟩ := W.edge h ok
    exact viaOct h.1 i.1 z lap.noext c (W.edge i a).2
  · obtain ⟨_, _, _, h, i, z⟩ := lap.fe
    obtain ⟨a, c⟩ := W.edge h ok
    exact viaOct h.1 i.1 z lap.noext c (W.edge i a).2

/-- A span landing correctly at the split while respecting all earlier
support conditions. -/
public lemma Ready.wake {W : Wheel d C D} (h : W.Ready P Q S)
    (eq : x + y = d.top) (low : W.Low Q (W.tests x y)) (b : ℝ) :
    ∃ A : Sway S,
      (∀ X, W.Lands x X (A.J.func.obj X) ∧ W.Lands y X (A.J.func.obj X)) ∧
      (∀ X, W.Lands x X (A.L.func.obj X)) ∧
      (∀ X, W.Lands y X (A.R.func.obj X)) ∧
      (∀ X, W.Keeps X (A.tail X)) ∧
      (∀ p X, P.Low p X → P.Low (p - b) (A.tail X)) := by
  have g := h.board eq low
  obtain ⟨A, j, l, r, ⟨_, off⟩, t⟩ := g.sway (h.session g)
    (W.Lands x) (W.Lands y)
    (U := W.rate x) (V := W.rate y)
    (fun f => W.blazon f) (fun _ a => a) (fun _ a => a) b
  exact ⟨A, j, l, r, fun X => W.viaShift (off X), t⟩

end Wheel
end OAI.NumberTheory.Langlands.LatticeModifications.Capstan
