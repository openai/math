module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse

/-! # Criterion for watching a record -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
    (v : Monocle t U F a m)
    (S : (bare x U F m).studio.Sightline F.cone c Y)

variable {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}

variable (p : (bare x U F m).test.Packet)


abbrev BareLive (a : ℚ) (w : (x.scene U F m).seed.Obj) (y : ℚ) :=
  XP.Live F a (port U F m w p).tag.width y

abbrev Indicator (f : B ⟶ ((x.scene U F m).gen c).obj w)
    (l : (bare x U F m).roll.live w p)
    {u : Entry I ℚ} (h : Monocle.Val U F a m ⟨(port U F m w p).box, u⟩) :=
  Same (((bare x U F m).studio.seen F.cone c Y p).map f ≫
    mark U F m c Y S w p l (v.ok h)) (Y.up.map (v.ι h))

def Watches (f : B ⟶ ((x.scene U F m).gen c).obj w) (y : ℚ) :=
  ∀ l : BareLive p a w y,
    ∃ u : Entry I ℚ, u.yaw = y ∧
      ∃ h : Monocle.Val U F a m ⟨(port U F m w p).box, u⟩, Indicator v S p f l.white h

variable {u : Entry I ℚ}

lemma Monocle.form {q : Sheet (x.machine m).N ℚ} (h : Monocle.Val U F a m q)
    (yaw : q.tag.yaw = y) :
    (v.ι h).range = cut t U F a m y (v.ok h) (Office.forms _ q.box) := by
  subst y
  exact v.room h

variable {v S p}

lemma Watches.indicator (hw : Watches v S p f y)
    (l : BareLive p a w y) (h : Monocle.Val U F a m ⟨(port U F m w p).box, u⟩)
    (yaw : u.yaw = y) : Indicator v S p f l.white h := by
  obtain ⟨_,i,k,hk⟩ := hw l
  exact hk.trans (same_up _ (v.monic k) (v.monic h)
    ((v.form k i).trans (v.form h yaw).symm))

lemma Watches.records (hw : Watches v S p f y) :
    RecordsAt t U F a m c w y f Y S p := by
  intro l
  obtain ⟨_,i,k,hk⟩ := hw l
  refine ⟨l.white, v.ok k, fun r hr => ?_⟩
  exact hk.trans (same_up _ (v.monic k) (Sb.incl_monic _)
    ((v.range k i hr).trans (Sb.range_incl _).symm))


abbrev PulseAt (v : Monocle t U F a m)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    (f : B ⟶ ((x.scene U F m).gen c).obj w)
    {p : (bare x U F m).test.Packet}
    (l : (bare x U F m).roll.live w p)
    (h : Monocle.Val U F a m ⟨(port U F m w p).box, u⟩) :=
  Same (((bare x U F m).studio.seen F.cone c Y p).map f ≫
    (Studio.Sightline.iso S w p l).hom) (Y.up.map (v.fee h))

omit [Serre.Available] in
lemma Same.postIso_iff {C : Type} [Category C] {X Z A B : C}
    {f : X ⟶ A} {g : Z ⟶ A} (i : A ≅ B) :
    Same (f ≫ i.hom) (g ≫ i.hom) ↔ Same f g :=
  ⟨Same.cancel _, fun h => h.post _⟩

lemma indicator_iff (l : (bare x U F m).roll.live w p)
    (h : Monocle.Val U F a m ⟨(port U F m w p).box, u⟩) :
    Indicator v S p f l h ↔ PulseAt v S f l h := by
  unfold Indicator PulseAt
  refine Iff.trans ?_ (Same.postIso_iff (Y.up.mapIso (faceIso (v.target h))))
  refine iff_of_eq (congrArg₂ Same ?_ ?_)
  · exact (Category.assoc ..).symm
  · exact (congrArg Y.up.map (v.fee_target h).symm).trans (Y.up.map_comp _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
