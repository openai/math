module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
# Slim palette within a campaign

We consider two palettes at the **same** appointment stop, with
any travel here done on records also valid for the wider palette.
Geometric hypothesis: one full imaginary vector of the wider
palette is represented (in panels) by a vector, not necessarily
positive, on the smaller. Equivalently, any positive imaginary
vector on the smaller is so represented by *some* positive
imaginary vector on the wider (see `Thin.hem`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  (P : Pulp W)

/-- Forget the side, polarize, take spans across jumps. -/
def panels (G : Face) : (G → ℝ) →ₗ[ℝ] (S.clock.Panel → ℝ) :=
  S.clock.span ∘ₗ S.clock.bleed ∘ₗ P.t.sched.paint G

theorem panels_polar (G : Face) (x : G → ℝ) :
    P.panels G x = S.clock.span (S.clock.polar (fun i : G => P.t.colors i) x) :=
  congrArg S.clock.span (S.clock.bleed_tint (fun i : G => P.t.sched.side i) (fun i => P.t.colors i) x)

-- As Rebook `paint_all`.
lemma panels_extendTo {f g : Face} (sub : f ⊆ g) (w : f → ℝ) :
    P.panels g (f.extendTo g w) = P.panels f w := by
  symm
  apply congrArg (fun v => S.clock.span (S.clock.bleed v))
  simp only [Schedule.paint, ClockData.tint_apply]
  apply Fintype.sum_of_injective (Set.inclusion (show (f : Set Col) ⊆ g from sub))
    (Set.inclusion_injective _)
  · intro x hx
    have : x.val ∉ f := fun h => hx ⟨⟨_, h⟩, rfl⟩
    rw [Face.extendTo_apply, Face.extend_apply, dite_eq_right this, zero_smul]
  · intro x
    rw [Face.extendTo_apply]
    change _ = f.extend w (x : Col) • _
    rw [Face.extend_apply, dite_eq_left (show x.val ∈ f from x.2)]
    rfl

structure Thin (G₀ G : Face) : Prop where
  sub : G₀ ⊆ G
  slots : G₀.slots = G.slots
  axes : ∃ x y, (orth G).Pos y ∧ P.panels G₀ x = P.panels G y

lemma Thin.self (G : Face) : P.Thin G G :=
  ⟨le_rfl, rfl, _, _, (orth G).unit_pos, rfl⟩

open Filter _root_.Topology in
lemma Thin.hem {P : Pulp W} {G₀ G} (h : P.Thin G₀ G) {z} (hz : (orth G₀).Pos z) :
    ∃ y, (orth G).Pos y ∧ P.panels G₀ z = P.panels G y := by
  obtain ⟨x,y,p,e⟩ := h.axes
  have t : Tendsto (fun r : ℝ => z - r • x) (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous fun r : ℝ => z - r • x := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r,hr,hz'⟩ := (eventually_mem_nhdsWithin.and (t.eventually
    ((orth G₀).isOpen.mem_nhds hz))).exists
  change (orth G₀).Pos _ at hz'
  refine ⟨G₀.extendTo G (z - r • x) + r • y, ?_, ?_⟩
  · rw [← Face.route_vec]
    exact ((G₀.safe_route G).nn hz'.nn).add_pos (p.smul hr)
  · rw [map_add, panels_extendTo _ h.sub, map_sub, map_smul, map_smul, e, sub_add_cancel]

variable [VelocityKit.{0}] [Serre.Available.{0}] [Reamp.{0}]

/-- At rank. -/
abbrev rankEntry {I : Type} {U : UFrame I} (c : Seal.Mode)
    (G₀ G : Face) (i : P.SeatPad U) :=
  (P.seat.years I).next U c G₀ i.data G i.data

/-- At width. -/
abbrev widthEntry (pol : P.act.Polished) (c : Seal.Mode)
    (G₀ G : Face) (H : ℝ) (m) :=
  ((P.film pol).years fun _ => H).next frame c G₀ m G m

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
