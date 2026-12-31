module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Reading at the joint Pearl

We close a small loop of identification.
On two Pearls: product reading at the joint Pearl, literally by
multiplication of the two packets each year (eventually).
This gives a passive isomorphism, the wire product to the joint wire,
carrying **every** applicable mask, passively.
Thus one can check the input to the pairing using single-word endpoints.

Corollary of Atrise bundled-pair machinery: extract the passive isomorphism;
show the masks read through it using `Pearl.sync`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

set_option autoImplicit false

open Atrise Hold Tide Stereo Filter

/-- Packaging one year's word to the one-term packet. -/
abbrev Pearl.pack {F : Face} (x : Pearl f U m F) (i : I) :=
  stage (f.press m) i (deg (x.bag i)) (((f.years I) i).wires (x.aux i))

lemma Pearl.packed {F : Face} (x : Pearl f U m F) (i : I) : (x.pack i).IsIso :=
  (tBraid ..).hom_isIso.seq (bipro.singleton (fun _ : Unit => _) ()).inv_isIso

variable {p : (f.years I).Buttons} {s : ℕ → ℕ} {t : Twin}
    (re : Ready U p s t m)
    (x : Pearl f U m t.fx)
    (y : Pearl f U m t.fy)

include re in
lemma jointGraft : t.fx.Graft t.fy t.face :=
  ⟨by simp [re.good.left,re.good.right,re.good.ne],rfl⟩

abbrev joinedPearl :=
  joint x y (jointGraft re) (joint_click re x.wave y.wave) re.xy

/-- Annual fusion is multiplication on the literal words,
including their auxiliary factors. -/
def JointYear (v : Mor (x.slate.tray ⊗ₒ y.slate.tray) (joinedPearl re x y).slate.tray) :=
  let z := joinedPearl re x y
  ∀ᶠ i in U.f, ∃ c : CatWords (x.bag i) (y.bag i) (z.bag i),
    ((f.beam U i).map v).IsIso ∧
    Pane (zip (((f.press m).R i).mul c.add)
      (((f.years I) i).wires.mul (x.aux i) (y.aux i)).hom) ((f.beam U i).map v)
      (x.pack i) (y.pack i) (z.pack i)

variable [Serre.Available.{0}]

def jointWire (v : Mor (x.slate.tray ⊗ₒ y.slate.tray) (joinedPearl re x y).slate.tray) :
    Mor (x.slate.full ⊗ₒ y.slate.full) (joinedPearl re x y).slate.full :=
  ((f.via U).mul _ _).hom ≫ₐ (f.via U).map v

private lemma solo_spool {a b : Slate f U m} (t : Tape (f.press m) a.box b.box)
    (v : Mor a.tray b.tray)
    (h : ∀ᶠ i in U.f, t.map (f.lamp m) i = (f.lamp m i).eval.map ((f.beam U i).map v)) :
    a.solo.hom ≫ₐ mealMap U (f.lamp m) t =
      (f.see U).map ((f.via U).map v) ≫ₐ b.solo.hom := by
  rw [a.solo_meal, f.hum_pas]
  congr 1
  exact (f.setting U).plan.map_congr_ae _ _ h

abbrev jointBundle :=
  bundle x y (jointGraft re) (joint_click re x.wave y.wave) re.xy

lemma JointYear.iso
    {v : Mor (x.slate.tray ⊗ₒ y.slate.tray) (joinedPearl re x y).slate.tray}
    (h : JointYear re x y v) : (jointWire re x y v).IsIso := by
  refine (IsoA.hom_isIso ..).seq (f.via_iso U _ ?_)
  filter_upwards [h] with i ⟨_,iso,_⟩
  exact iso

lemma jointWire_eq :
    ∃ v, JointYear re x y v ∧
      (f.see U).map (jointWire re x y v) ≫ₐ (joinedPearl re x y).slate.solo.hom =
        x.slate.fuse y.slate ≫ₐ mealMap U (f.lamp m) (jointBundle re x y) := by
  choose! a iso cover pane using bundle_year x y (jointGraft re)
    (joint_click re x.wave y.wave) re.xy
  have cats := splice_text x y (jointGraft re)
  have split := Slate.splits re x.clicks.floats y.clicks.floats
  let b : Mor split.poses.slate.tray (joinedPearl re x y).slate.tray := f.spool U a
  refine ⟨split.poses.weave ≫ₐ b, ?_, ?_⟩
  · filter_upwards [cats,split] with i c s
    exact ⟨c,s.seq (iso i c),pane i c⟩
  · rw [split.poses.fuse, Mor.seq_assoc, solo_spool _ b (cats.mono fun i c => cover i c)]
    simp [jointWire, Slate.Poses.band]

theorem joint_takes
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z} {wide fee}
    (e : Echo U f.W) (hi : f.W.Inert)
    (good : r.Good (m.station U t.face) wide fee)
    (high : wide (x.fare + y.fare)) :
    ∃ v, JointYear re x y v ∧ (jointWire re x y v).IsIso ∧
      ∀ k, let z := joinedPearl re x y
        z.slate.Takes (r.k z.fare _ k)
          ((jointWire re x y v).push (x.cut y r k)) := by
  obtain ⟨v,d,eq⟩ := jointWire_eq re x y
  refine ⟨v,d,d.iso _ _ _,?_⟩
  intro k z
  obtain ⟨iso,read⟩ := x.sync re hi good e y high k
  rw [Slate.Takes, (f.scales_see U).exact.sub_push, ← Mor.seq_push,
    eq, Mor.seq_push, read, iso.epic.push_pull]
  have buy := bundle_buy x y (jointGraft re) (joint_click re x.wave y.wave)
    re.xy good high k
  rw [← buy]
  exact (bundle_iso ..).epic.push_pull _

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
