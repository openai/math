module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeOperations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Single-site wires

Also zero-dimensional registers; any bulk at which their dimension is bounded.
Adapted from Scroll, the cell maps and column costs in `Schanuel.Presentation`.
See also Probe-like `rd` in Schanuel.Window. Further credits as in sources.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Matrix
open scoped Classical

variable {ι : Type}

abbrev ValuedScale.Width (m : ValuedScale ι) (d : Bulk ι) (X : Frame ι) :=
  Cap m.U (fun i => X.dim i / d i)

abbrev ValuedScale.Site (m : ValuedScale ι) (y : ι → ℝ) :=
  Cap m.U (fun i => |y i| / m.eps i)

lemma ValuedScale.site_zero (m : ValuedScale ι) : m.Site 0 := by
  simp only [ValuedScale.Site, Pi.zero_apply, abs_zero, zero_div]
  exact Cap.const 0

section

variable {X Y : Type} {y : ℝ}

/-- The matrix is an identity, up to where the columns sit, and the layout
is atomic. -/
structure AtomicWire (y : ℝ) (g : Gen X) : Prop where
  coords : ∃ p : X → g.portLayout.port, Function.Injective p ∧ g.mat = probe p
  atomic : g.portLayout.net = .atom y _

namespace AtomicWire

lemma rows {g : Gen X} (h : AtomicWire y g) (a : Y → X) (ha : Function.Injective a) :
    AtomicWire y (g.rows a ha) := by
  obtain ⟨p,i,e⟩ := h.coords
  exact ⟨⟨p ∘ a,i.comp ha,congrArg (·.submatrix a id) e⟩, h.atomic⟩

lemma field {g : Gen X} (h : AtomicWire y g) (K : Subfield ℂ) : InMat K g.mat := by
  obtain ⟨p,-,e⟩ := h.coords
  rw [e]
  exact InMat.one.submatrix p id

lemma portLayout {g : Gen X} (h : AtomicWire y g) : g.portLayout = .atom y g.portLayout.port := by
  exact congrArg (fun z => { g.portLayout with net := z }) h.atomic

variable [Fintype X]

lemma wire [Nonempty X] (y : ℝ) : AtomicWire y (Gen.wire y X) :=
  ⟨⟨id,Function.injective_id,rfl⟩, rfl⟩

/-- Identity wire (empty: unique rowless matrix with one column). -/
def bare (y : ℝ) (X : Type) [Fintype X] : Gen X :=
  if _ : Nonempty X then Gen.wire y X
  else letI : IsEmpty X := not_nonempty_iff.mp ‹_›
       (Gen.wire y Unit).rows (fun _ => ()) (Function.injective_of_subsingleton _)

lemma bare_wire [Nonempty X] : bare y X = Gen.wire y X := dite_eq_left ‹_›

lemma of_bare (y : ℝ) : AtomicWire y (bare y X) := by
  unfold bare; split
  · exact wire y
  · exact (wire y).rows _ _

end AtomicWire
end

namespace AtomicWire

variable {m : ValuedScale ι} {d : Bulk ι} {X : Frame ι} {y : ι → ℝ}

@[implicit_reducible]
def briq (hx : m.Width d X) (hy : m.Site y)
    {g : ∀ i, Gen (X i)} (h : ∀ i, AtomicWire (y i) (g i)) : BoundedGenerator m d X where
  gen := g
  dim := hx
  rad := hy.of_le fun i =>
    div_le_div_of_nonneg_right (by rw [(h i).portLayout]; exact PortLayout.rad_atom_le ..)
      (m.eps_pos i).le
  sites := (Cap.const 2).of_le fun i => by rw [(h i).portLayout]; exact atom_sites_card ..
  field i := (h i).field _

/-- Canonical wire scroll. -/
@[implicit_reducible]
def spool (hx : m.Width d X) (hy : m.Site y) : Scroll m d X :=
  (briq hx hy (fun _ => of_bare _)).scroll

end AtomicWire

/-- Wire in the lattice. -/
def PriceSystem.wireLat (C : PriceSystem ι) {X : Frame ι} {d : Bulk ι} (hx : C.Width d X)
    {y : ι → ℝ} (hy : C.Site y) : AmbientLattice C d X :=
  (AtomicWire.spool hx hy).lat C

/-- Origin (also on a possibly empty register). -/
abbrev PriceSystem.originLat (C : PriceSystem ι) {X : Frame ι} {d : Bulk ι} (hx : C.Width d X) :=
  PriceSystem.wireLat C hx C.site_zero

/-- Charged log operator norm asymptotically bounded above. -/
def ValuedScale.Tariff (m : ValuedScale ι) {X Y : Frame ι} (M : Mats Y X) (r : ℝ) : Prop :=
  ∀ s : ℝ, r < s → ∀ᶠ i in m.U, m.fire.On (M i) (Real.exp (s / m.t i))

end OAI.NumberTheory.Transcendence.PeriodBounds
