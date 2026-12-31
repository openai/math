module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Imprint
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Isomorphism of probe-valued evaluations

After forgetting Koszul nullity, the comparison of lights makes
sense even before a stencil and calibration are given. And this
doesn't lose information for comparing the lights: full
faithfulness brings us back.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax
open Bonus Emission PIT Supply FullTest _root_.CategoryTheory DG Probe
-- Control projection defeq costs.
set_option backward.isDefEq.lazyProjDelta false

variable {σ τ : Type} {d : σ → ℕ} {g : τ → ℕ}

section

variable {ι : Type} {S : Test ι} {C D : DGCat.{0}} {v : Lab.Stencil σ ι}

private def haze (w : C ⟶ S.Rep D) (l : Line ℚ d ⥤ S.Packet) [l.Additive] :
    C.Obj ⥤ (cpx (Line ℚ d) ⇉ D).Obj :=
  w.h ⋙ (S.q.pre D).h ⋙ ((cpx.map l).enh.pre D).h

private theorem coast_haze (w : C ⟶ S.Rep D) (l : Line ℚ d ⥤ S.Packet) [l.Additive]
    (j : Line ℚ g ⥤ Line ℚ d) [j.Additive] :
    haze w (j ⋙ l) = haze w l ⋙ ((cpx.map j).enh.pre D).h := by
  unfold haze
  rw [cpx.map_comp,Strict.comp_enh,DGCat.Obj.comp_pre,Strict.comp_h]
  rfl

variable (M : Metal)

private abbrev filterLight (d : σ → ℕ) : (M.probe d).Obj ⥤ (cpx (Line ℚ d) ⇉ M.C).Obj :=
  ((spec ℚ d).incl.pull M.C).h

private theorem liftLight (u v : Light C M d)
    (i : u.h ⋙ filterLight M d ≅ v.h ⋙ filterLight M d) : Nonempty (u.h ≅ v.h) := by
  have q : ((spec ℚ d).incl.pull M.C).QFF := DG.Shape.Marks.qff _ _
  have : (filterLight M d).Full := q.full
  have : (filterLight M d).Faithful := q.faithful
  exact ⟨((Functor.whiskeringRight ..).obj (filterLight M d)).preimageIso i⟩

private def spill [RoofLaw] [Fintype σ] (w : C ⟶ S.Rep M.C)
    (l : S.Pencil d v) :
    (w ≫ l.light M).h ⋙ filterLight M d ≅ haze w l.f := by
  refine Functor.isoWhiskerRight
    (w.hComp _ ≪≫ Functor.isoWhiskerLeft _ (l.light_h M)) _ ≪≫ ?_
  let r := (spec ℚ d).incl
  have e : (r.pull S.T).obj l.arm = l.view := by
    change (spec ℚ d).under l.arm = _
    rw [Test.Pencil.arm,ofKS,(spec ℚ d).under_lift]
  change w.h ⋙ (l.arm.pre M.C).h ⋙ (r.pull M.C).h ≅ _
  rw [← Strict.comp_h, ← DGCat.Obj.pull_pre, e, Test.Pencil.view,
    DGCat.Obj.comp_pre,Strict.comp_h]
  exact Iso.refl _

end

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {p : P.x.Buttons} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
    {r : Rule P d}

section

variable {Y : Mint P.heart} {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}
    (w : P.Monitor s Y π z)

/-- The condition, not requiring calibration. -/
private def comparable (u : Copy P π r) : Prop :=
  ∃ _a : (r.pipe _ u.runs).Additive,
    letI := u.add
    Nonempty (@haze _ _ _ _ _ _ (P.bill.studio.look Y P.F.cone m) (r.pipe _ u.runs) _a ≅
      haze w.view u.acts.line)

private theorem comparable_cut {u : Copy P π r} (i : comparable w u)
    (j : Line ℚ g ⥤ Line ℚ d) (add' : j.Additive) (k : Keeps j) :
    comparable w (u.cut j add' k) := by
  have := u.add
  obtain ⟨_,⟨i⟩⟩ := i
  refine ⟨inferInstanceAs (j ⋙ r.pipe _ u.runs).Additive,⟨?_⟩⟩
  exact (eqToIso (coast_haze _ (r.pipe _ u.runs) j)) ≪≫
    Functor.isoWhiskerRight i _ ≪≫
    (eqToIso (coast_haze _ u.acts.line j)).symm

variable [CanvasLaw]

private theorem comparable_iff [Fintype σ]
    (u : Copy P π r) {v} (c : r.Calibrated P.bill.edict v) :
    comparable w u ↔
      Nonempty ((P.bill.studio.look Y P.F.cone m ≫ c.pencil.light Y.metal).h ≅
        (w.flame (u.issue c)).h) := by
  let a := spill Y.metal (P.bill.studio.look Y P.F.cone m) c.pencil
  let b := spill Y.metal w.view (u.issue c)
  constructor
  · rintro ⟨_,⟨i⟩⟩
    exact liftLight _ _ _ (a ≪≫ i ≪≫ b.symm)
  · rintro ⟨i⟩
    exact ⟨c.add,⟨a.symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ b⟩⟩

variable [GridLaw] [Forge.WheelLaw] (h : Show P s π) (emb : P.Embroidered s)

include emb in
private theorem comparable_bound (y : Y.Good 1) (ce : e.Certified)
    (x : P.bill.studio.Sightline P.F.cone m Y) (b : Bound P π p s r) :
    comparable w (b.weak.copy h) := by
  induction b with
  | @day σ _ _ ok cov ent _ ready budget =>
    let := Fintype.ofFinite σ
    let c := day_calibrated h ok ready budget
    let u := (WeakBound.day (P := P) ok ready budget).copy h
    obtain ⟨_,_,f⟩ := u.embroidery c h emb cov ent y ce w x
    obtain ⟨i,-⟩ := f
    exact (comparable_iff w u c).mpr ⟨i⟩
  | cut j add k _ ih => exact comparable_cut w ih j add k

theorem Bound.gleam [Fintype σ] (y : Y.Good 1) (ce : e.Certified)
    (x : P.bill.studio.Sightline P.F.cone m Y)
    (b : Bound P π p s r) {v} (c : r.Calibrated P.bill.edict v) :
    Nonempty ((P.bill.studio.look Y P.F.cone m ≫ c.pencil.light Y.metal).h ≅
      (w.flame ((b.receipt h emb).issue c)).h) :=
  (comparable_iff w _ c).mp (comparable_bound w h emb y ce x b)

end

theorem Selvedge.build [GridLaw] [Forge.WheelLaw] [MoritaLaw] [PaintLaw] [SurfaceLaw]
    {d} (age : P.x.Age P.U p s d P.F P.m)
    (old : P.bill.Stocked (P.F.light s))
    (emb : P.Embroidered s)
    (sight : ∀ m (Y : Mint P.heart), Y.Good 1 →
      Nonempty (P.bill.studio.Sightline P.F.cone m Y)) :
    Selvedge P p s := by
  have shows {π} (arm : (stock P π).Arsenal s) : Show P s π :=
    let a := SurfaceLaw.holds P age arm
    ⟨old, arm, a.detects, a.valid.rich.toGood⟩
  have a := PaintLaw.freeArsenal P age
  exact {
    strict := Bound.receipt (shows a) emb
    trimmed := fun arm => Bound.receipt (shows arm) emb
    high arm := (shows arm).correct.high
    arsenal := a
    copy arm := WeakBound.copy (shows arm)
    light arm b _ c _ y _ _ ce _ w :=
      Bound.gleam w (shows arm) emb y ce (sight _ _ y).some b c
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
