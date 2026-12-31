module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Once
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow

/-!
# Ray criterion

Choose pencil along this ray, accounting for seed width. Although the
ray stencil need not cover, the light is still vivid, since the ray
points strictly inside. Rank-one packets of given width are unique up
to iso, so again use agreement transfer on this light.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission Oriel
open scoped Ac

-- Composite evaluations.
set_option backward.isDefEq.lazyProjDelta false

variable [CastLaw] [XP.Service] [OpenWater] [HarborCore]
    [MonocleAPI] [CanvasLaw] [DayLaw]

private theorem beam_test [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : XP.Narrow x} {U : UFrame I} {F : Face} {m : T.Records}
    {c : Seal.Mode} {w : (x.scene U F m).seed.Obj} {a b s} (hb : t.Backed U F a m b s)
    {Y : Mint (bare x U F m).studio.heart} {r : ℝ} (y : Y.Good r) (o v : F → ℚ)
    (hv : ∀ i, 0 < v i) {P X Z} {f : X ⟶ seed U F m c w} {g : Z ⟶ _}
    (p : Pos U F m c w P f) :
    Pos U F m c w P g ↔ OnRay U F m c w Y o v P g := by
  have pr := hb.choose_spec.age.polished.toProduction
  let B := bare x U F m
  let b := (B.grove.sheet w).tag.width
  let o' := o - F.pack b
  have dir : B.test.cone.Pos (qr v) := by
    intro i
    change 0 < (v i : ℝ)
    exact_mod_cast hv i
  obtain ⟨_,_,pin⟩ := pr.rich.pencil (beam o' v) (fun _ => dir)
  let D := flowing c w pin.some pr (beam_grows _ _ hv) y (pr.valid.sightline c y).some
  have widths (x) : D.width x = F.extend (o + x () • v) := by
    have wt : F.supports b := (pr.toSetup.parcel w).approaches.supports
    refine (pencil_width pin.some x).trans ?_
    change b + _ = _
    rw [beam_label, show o' = o - F.pack b from rfl, sub_add_eq_add_sub, _root_.map_sub,
      wt.extend_pack, add_comm b, sub_add_cancel]
  constructor
  · intro pg
    have l : Tendsto (fun t : ℚ => fun _ : Unit => t) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop (b ())).mono fun _ h _ => h
    filter_upwards [l.eventually ((D.has_slot hb).and (D.wide.eventually pg))] with t ht
    exact ⟨viewer D.good D.sight ht.1, rfl, widths _, D.pin.rank _, ht.2 _ rfl⟩
  · intro ray
    refine of_beam pr.rich.toRanked D (vivid_forward (pr.valid.shines c y pin.some) y.metal
      (beam_maps o' v hv)) p ?_
    filter_upwards [beam_eval.eventually ray] with t ht
    rwa [widths]

theorem ray : RayAPI where
  criterion o v := fun hb p y hv => beam_test hb y o v hv p

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
