module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.WitnessSlot
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High

/-! # Displaying carved arrows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Through-composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

/-- A pencil in bare with packet price up to full width.
Only assumes cofinal label. -/
structure Exhibit
    (w : (x.scene U F m).seed.Obj)
    (c : Seal.Mode)
    (Y : Mint (bare x U F m).studio.heart)
    (d : σ → ℕ) where
  st : Stencil σ F
  pin : (bare x U F m).test.Pencil d st
  sight : (bare x U F m).studio.Sightline F.cone c Y
  r : ℝ
  good : Y.Good r
  wide : Tendsto
    (fun t => (port U F m w (pin.f.obj (bundle d t))).tag.width)
    atTop (upper F)

namespace Exhibit

variable (dsp : Exhibit w c Y d)

variable [RoofLaw]
abbrev lamp := (bare x U F m).studio.lamp F.cone c Y dsp.pin

abbrev ev (t : σ → ℚ) := Light.eval dsp.lamp t

abbrev packet (t : σ → ℚ) := dsp.pin.f.obj (bundle d t)

abbrev width (t : σ → ℚ) := (port U F m w (dsp.packet t)).tag.width

abbrev slot (t : σ → ℚ) := WitnessSlot w (dsp.packet t)

abbrev through (t : σ → ℚ) :=
  (bare x U F m).studio.lampTrace F.cone c Y dsp.pin (bundle d t)

abbrev verifies {t} (a : dsp.slot t) :=
  (dsp.through t).app (((x.scene U F m).gen c).obj w) ≪≫
    Studio.Sightline.iso dsp.sight w (dsp.packet t) a.live ≪≫
      Y.up.mapIso (faceIso ((step x U).totalIso _ a.ok))


omit [RoofLaw] in
lemma has_slot [CastLaw] [Service] [MonocleAPI] [OpenWater] [HarborCore]
    {t : Narrow x} {a : ℚ} (hb : t.Backed U F a m b s) :
    ∀ᶠ u in atTop, dsp.slot u :=
  (dsp.wide.eventually (upper_white F)).mono fun _ h => witnessSlot hb h

def Check (P : Paint x m) (f : X ⟶ ((x.scene U F m).gen c).obj w)
    {u} (z : dsp.slot u) :=
  Same ((dsp.ev u).map f ≫ (dsp.verifies z).hom) (Y.up.map (z.coin P).incl)


lemma checked [WhAPI] (h : Carve U b s c F m w P f) :
    ∀ᶠ u in atTop, ∀ z : dsp.slot u, dsp.Check P f z := by
  obtain ⟨t,a,y,_,hb,hf,rfl⟩ := h
  have hy : 0 ≤ y := by obtain ⟨h,-⟩ := hf; exact h
  have k := hb.choose_spec
  filter_upwards [dsp.wide.eventually (upper_live k.age.nonempty k.lit.pos hy)] with u live z
  obtain ⟨l,ok,e⟩ := WhAPI.records hb hf dsp.good dsp.sight (dsp.pin.rank u) live
  let v := mark U F m c Y dsp.sight w _ z.live z.ok
  change Same ((dsp.ev u).map f ≫ (dsp.through u).hom.app _ ≫ v) _
  rw [← Category.assoc]
  exact ((Same.of_iso _ _ (dsp.through u) f).post v).trans (e _ z.forms)

end Exhibit
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
