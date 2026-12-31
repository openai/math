module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Exhibit

/-! # Packet widths along an outward pencil -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {st : Stencil σ F} (pin : (bare x U F m).test.Pencil d st)
  {n : ℕ} (pr : (bare x U F m).Production F.cone n)

lemma pencil_width (t : σ → ℚ) :
    (port U F m w (pin.f.obj (bundle d t))).tag.width =
      ((bare x U F m).grove.sheet w).tag.width + F.extend (st.label t) := by
  erw [port, Playbill.plate_width,← pin.label]
  exact congrArg (_ + ·) (pin.f.obj (bundle d t)).2.approaches.supports.extend_pack.symm

include pr in
lemma pencil_wide (grows : Tendsto st.label atTop atTop) :
    Tendsto
      (fun t => (port U F m w (pin.f.obj (bundle d t))).tag.width)
      atTop (upper F) :=
  ((enter_upper (pr.toSetup.parcel w).approaches.supports).comp grows).congr'
    (.of_forall fun t => (pencil_width pin t).symm)


variable (w c) {r : ℝ}

abbrev flowing (grows : Tendsto st.label atTop atTop) (y : Y.Good r)
    (S : (bare x U F m).studio.Sightline F.cone c Y) :
    Exhibit w c Y d :=
  ⟨st,pin,S,r,y,pencil_wide pin pr grows⟩

include pr in
lemma Exhibit.vivid [CastLaw] [CanvasLaw]
    (dsp : Exhibit w c Y d) (covers : dsp.st.Covers F.cone) :
    Vivid dsp.lamp :=
  Oriel.vivid (pr.valid.shines c dsp.good dsp.pin) dsp.good.metal covers

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
