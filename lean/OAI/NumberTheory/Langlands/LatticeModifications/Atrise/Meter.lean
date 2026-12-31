module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch

/-!
# Annual quotes pass through fusion
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise
open scoped Ac

section
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [Serre.Available.{0}]
    {U : UFrame I} (P : ULPlan U C)

private theorem joinMeter
    (X : P.cat) {Y Z W : ∀ i, C i}
    (y : P.ok Y) (z : P.ok Z) (w : P.ok W)
    (a : ∀ i, Mor (X.rep i) (Y i)) (b : ∀ i, Mor (Y i) (Z i))
    (c : ∀ i, Mor (Z i) (W i)) (A : Mor X (P.obj Y y)) (e : A = P.map _ _ a)
    (p : ∀ i, Sb (W i)) :
    ((A ≫ₐ (P.totalIso Y y).inv ≫ₐ P.totalMap Y Z b) ≫ₐ P.totalMap Z W c).pull
      ((P.totalIso W w).hom.pull (P.sub _ p)) =
      P.sub X (fun i => (a i ≫ₐ b i ≫ₐ c i).pull (p i)) := by
  refine Eq.trans ?_ (P.sub_pull X (P.obj W w) _ p).symm
  rw [← Mor.seq_pull, e, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc,
    P.totalMap_hom _ _ z w,
    ← Mor.seq_assoc (P.totalMap Y Z b), P.totalMap_hom _ _ y z,
    Mor.seq_assoc, ← Mor.seq_assoc (IsoA.inv ..), IsoA.inv_hom, Mor.aid_seq,
    ← P.map_seq, ← P.map_seq]

end

open Emission Stereo Supply PIT Cuisine Pair Illum

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
variable [Serre.Available.{0}]
variable (x y z : Slate f U m)
variable (c : Tape (f.press m) (x.box.mul y.box) z.box)

abbrev tally : Table I :=
  ⟨U,(fun i => (f.lamp m i).H),glow (f.lamp m) z.box⟩

abbrev fuseCell (i : I) :
    Mor (f.see U (x.full ⊗ₒ y.full) |>.rep i) (tally z |>.X i) :=
  f.W.F.map (f.t.contract.mul (x.tray.val i) (y.tray.val i)).hom ≫ₐ
  ((f.lamp m) i).eval.map ((f.press m).mult i (x.box i) (y.box i)) ≫ₐ
  c.map (f.lamp m) i

abbrev fusion := x.fuse y ≫ₐ mealMap U (f.lamp m) c

theorem joined
    (room : (plank U (f.lamp m)).ok (glow (f.lamp m) (x.box.mul y.box)))
    (p : (tally z).Domain) :
    (fusion x y z c).pull ((tally z).vote p) =
      (plank U (f.lamp m)).sub _ (fun i => (fuseCell x y z c i).pull (p i)) := by
  rw [Table.vote_eq _ z.room]
  refine joinMeter (plank U (f.lamp m)) (f.see U (x.full ⊗ₒ y.full))
    ((f.setting U).ok (x.tray ⊗ₒ y.tray))
    room z.room
    (fun i => f.W.F.map (f.t.contract.mul (x.tray.val i) (y.tray.val i)).hom)
    (fun i => ((f.lamp m) i).eval.map ((f.press m).mult i (x.box i) (y.box i)))
    (c.map (f.lamp m))
    ((f.see U).map ((f.via U).mul x.tray y.tray).hom)
    ?_ p
  exact (U.ranked (fun _ => f.H)).sendFamily_map _ _ _
    (U.pass_ranked _ (fun _ => f.scale))
    (x.full ⊗ₒ y.full) (f.via U (x.tray ⊗ₒ y.tray))
    (fun i => (f.t.contract.mul (x.tray.val i) (y.tray.val i)).hom)

theorem fused
    (room : (plank U (f.lamp m)).ok (glow (f.lamp m) (x.box.mul y.box)))
    {Z : Type} [GeneralizedBooleanAlgebra Z] (play : Z → (tally z).Domain)
    (raw : ∀ v, ∀ᶠ i in U.f, ∃ p, f.W.F.sub p =
      (fuseCell x y z c i).pull (play v i) ∧ RectApprox p 0)
    {v : Z} {q : Sb (meal U (f.lamp m) z.box)}
    (h : Heard (fun v => (tally z).vote (play v)) v q)
    {p} (reads : (f.see U).sub p = (fusion x y z c).pull q) :
    stepBank U (fun _ => f.H) p 0 := by
  refine solvent (Stock.Step.functor_scales U _ fun _ => f.scale)
    (fusion x y z c) ?_ h reads
  intro u
  rw [joined x y z c room]
  exact quoted (fun _ => f.scale) (raw u)

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
