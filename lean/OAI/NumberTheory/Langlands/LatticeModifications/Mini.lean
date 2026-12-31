module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Dual
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.Elastic
import OAI.NumberTheory.Langlands.LatticeModifications.Grant

/-! # Mini licence -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory DG Probe

namespace Licence

variable {ι : Type} [Fintype ι]
    (d : ι → ℕ) (S : Test ι) (A : Scene (Lab.orthant ι)) (M : Metal)
    (R : Roll A.seed S.Packet M.C.Obj) (m : Seal.Mode)
    {G : Graph} (f : G.Map A.seed)

/-- Also licenced to use the mini presentation along f;
the mini seal is the one in `Scene.Dense`. -/
structure Mini : Prop where
  small :
    let B := A.pre f
    Canonical d S G M (R.pre f) m
      (B.sec m).C (B.sec m).P.price (B.gen m)
  pin :
    let B := A.pre f
    Pinned m (B.sec m).C (B.sec m).P.price (B.gen m)
  crop :
    (A.pre f).At m (A.sec m).P.price ((A.gen m).pre f) 1 (A.crop m f)
  big : A.Dense m f →
    Canonical d S G M (R.pre f) m
      (A.sec m).C (A.sec m).P.price ((A.gen m).pre f)

end Licence

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Licence
variable [CanvasLaw]

theorem Studio.Valid.mini {ι : Type} [Fintype ι] {U : Studio ι} {b}
    (v : U.Valid (Lab.orthant ι) b) {d}
    (a : Axis d U.test) (cone : U.test.cone = Lab.orthant ι)
    {Y : Mint U.heart} (y : Y.Good 1) (m : Seal.Mode)
    {G} (f : Graph.Map G U.seed) :
    Mini d U.test (U.stage (Lab.orthant ι)) Y.metal (U.roll.post Y.up) m f := by
  let L := Lab.orthant ι
  let A := U.stage L
  let B := A.pre f
  let C := (U.pre f).stage L
  have w := v.pre f
  have b : B.Ready := v.ready.pre f
  have c := v.ready.crop m f
  have d := v.works.pre_transfer m f w.plank
  let g := C.go m (B.sec m).P.price (B.gen m)
  have i : C.At m (B.sec m).P.price (B.gen m) 1 g :=
    (w.ready.lift (fun _ => b.complete m) (fun _ => v.ready.complete m)
      c.shows (by rw [one_mul]; exact d.of_iso c.gen.some.symm)).1
  have : IsIso g :=
    w.ready.iso_of_split b (.id _) i (C.gen m) i.gen.some (Iso.refl _)
  have k := (w.canonical a cone y m).push i.shows i.gen
  exact ⟨k,⟨fun _ => b.complete m,
      fun r q s j => b.unique r ⟨j,q⟩ ⟨⟨Iso.refl _⟩,s⟩⟩,
    c,fun t => let _ := t.iso; k.push c.shows c.gen⟩

namespace Emission.Years

open Supply PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}

def Minis (x : Years K T) (U : UFrame I) (s : ℕ → ℕ) (F : Face) (m : T.Records) :=
  ∀ (Y : Mint (x.contents U)), Y.Good 1 →
    let A := x.scene U F m
    let B := (x.stage U).bill F m
    ∀ c {G} (f : Graph.Map G A.seed),
      Mini (F.degrees s) B.test A Y.metal (B.roll.post Y.up) c f

variable [CastLaw] {x : Years K T} {U : UFrame I} {s : ℕ → ℕ} {F : Face} {m : T.Records}

theorem Vetted.minis (h : x.Vetted U s F m) : x.Minis U s F m :=
  fun _ y c _ f =>
    h.production.valid.mini (F.axis_licence h.ruler.some) rfl y c f

omit [CanvasLaw] [CastLaw] in
theorem Age.vetted_for_minis [ZenithLaw] [Forge.DialLaw]
    {p d} (h : x.Age U p s d F m) : x.Vetted U s F m :=
  ⟨(ZenithLaw.polished h).toProduction, ⟨((h.ready (fun _ => id)).calibrated h).pencil⟩⟩

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
