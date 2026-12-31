module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain

/-!
# A single anchor for positive displacement

For one slot of stationary venue, `FirstLight` ensures all spot poses
at displacements above a fixed positive threshold are literally
contained in a single anchor (eventually), given native speeds and
compact-open root stabilizer.

* Side false; one positive depth.
* Same plaque (closed up), charted for the root.
* Center agrees with the root through the chosen depth.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open Topology.Langlands

open PressureRoots FieldSetup Plaque MGL Filter Set Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} (r : Station I l y) {U : UFrame I} {A : Badges}
  {j : ℕ} {f : Fleck r.v j} {x : l.RootDay (y j)}

attribute [local instance] PressureRoots.actionReanchor

private lemma footprint (h : f.FirstLight U x) :
    ∃ W : l.geometry.Foot, W.base = f.blot.d ∧
      (W.mask : Set (Offset S.n F)) = closure f.blot.mask ∧ W.Reads (l.dayK x) ∧
      f.blot.trace ⊆ W.trace := by
  let W : l.geometry.Foot :=
    ⟨f.blot.d, closure f.blot.mask, ⟨⟨isClosed_closure.measurableSet,
      MeasureTheory.measure_mono_null frontier_closure_subset f.blot.mask.property.null⟩,
      by rw [closure_closure]; exact f.blot.mask.property.compact⟩⟩
  refine ⟨W, rfl, rfl, ?_, image_mono subset_closure⟩
  unfold Geo.Foot.Reads
  rw [show (W.mask : Set (Offset S.n F)) = closure f.blot.mask from rfl, closure_closure]
  exact h.reads

private lemma coversZone (hv : ∀ i, r.v i = r.v0)
    (h : f.FirstLight U x)
    (nw : S.clock.Native p ((y j).order false) f.blot.w) {b : ℝ} (hb : 0 < b) :
    ∃ (c : (r.v0.quake j).String false), ∃ d > (0 : ℝ), Synch d x c ∧
      ∀ᶠ i in U.f, ∀ t ≥ b, ∀ z ∈ f.zone i t,
        Synch d c (z.string false) ∧ z.label ∈ f.blot.trace := by
  obtain ⟨a, ha, near⟩ := h.near
  obtain ⟨c, hc⟩ : ∃ c : (r.v0.quake j).String false, Synch a x c := by
    obtain ⟨i, z, -, hz⟩ := near.exists
    rw [← hv i]; exact ⟨z, hz⟩
  let D k := ((y j).arr false).boxSpeed p f.blot.w k * b
  obtain ⟨k, hk⟩ := Finite.exists_min D
  have dp : 0 < D k :=
    ((((y j).arr false).boxSpeed_fast p.2.pos nw).scale hb).pos k
  refine ⟨c, min a (D k), lt_min ha dp, hc.mono (min_le_left ..), ?_⟩
  filter_upwards [near] with i hi
  obtain ⟨u, mem, hu⟩ := hi
  intro t ht z hz
  have spot := f.zone_down nw ht hz
  rw [f.zone_of mem] at spot
  refine ⟨((hc.symm.trans hu).mono (min_le_left ..)).trans ?_, spot.2⟩
  exact (Box.link spot.1).mono fun k' => (min_le_right ..).trans (hk k')

theorem spot_domain (hv : ∀ i, r.v i = r.v0) (hj : A.slots = {j})
    (hk : IsCO (l.dayK x)) (h : f.FirstLight U x)
    (nw : S.clock.Native p ((y j).order false) f.blot.w) {b : ℝ} (hb : 0 < b) :
    ∃ a : MSAnchor (.facing (fun _ => false)) r.v0 A, ∃ d > (0 : ℝ),
      (∀ z s k, a.depth z s k = d) ∧
      (∀ z, (a.foot z).base = f.blot.d ∧
        ((a.foot z).mask : Set (Offset S.n F)) = closure f.blot.mask ∧
        (a.foot z).Reads (l.dayK x)) ∧
      (∃ h₁ h₂, Synch d x (a.center ⟨j,h₁⟩ ⟨false,h₂⟩)) ∧
      ∀ᶠ i in U.f, ∀ t ≥ b, ∀ P ∈ r.spot A f i t, ⟨i,P⟩ ∈ a.domain r := by
  obtain ⟨W, base, mask, reads, subset⟩ := r.footprint h
  obtain ⟨c, d, hd, root, all⟩ := r.coversZone hv h nw hb
  have jm : j ∈ A.slots := by simp [hj]
  have unique (z : A.slots) : z.val = j := by simpa [hj] using z.property
  let a : MSAnchor (.facing (fun _ => false)) r.v0 A := {
    side _ := {false}
    uses _ := rfl
    foot _ := W
    closed _ := mask.symm ▸ isClosed_closure
    chart _ := ⟨_, hk, reads⟩
    center z s := by
      rw [show s.val = false from s.property, unique z]
      exact c
    depth _ _ _ := d
    native _ _ := .const (Nat.one_le_cast.mpr p.2.one_lt.le) hd }
  refine ⟨a, d, hd, fun _ _ _ => rfl, fun _ => ⟨base, mask, reads⟩, ⟨jm, rfl, root⟩, ?_⟩
  filter_upwards [all] with i hi
  rintro t ht P ⟨⟨_, spot⟩, inside⟩
  obtain ⟨link, trace⟩ := hi t ht _ spot
  refine ⟨inside, ?_, ?_⟩
  · intro z
    rw [show z = ⟨j, jm⟩ from Subtype.ext (unique z)]
    exact subset trace
  · intro z
    rw [show z = ⟨j, jm⟩ from Subtype.ext (unique z)]
    intro s
    rw [show s = ⟨false, rfl⟩ from Subtype.ext s.property]
    exact link

end OAI.NumberTheory.Langlands.LatticeModifications.Station
