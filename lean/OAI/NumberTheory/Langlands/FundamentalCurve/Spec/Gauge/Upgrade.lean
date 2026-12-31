module

public import OAI.NumberTheory.Langlands.MeterTensor
public import OAI.NumberTheory.Langlands.Meter.Read
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Upgrade property for metric gauges and rank cells

Separates the argument:
* GaugeRec proves this from an edge-invariant system of motions;
* The final section of GaugeRec transfers this to scores.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge

open Set
open scoped RankMetric

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

/-- Closure properties on a system of cuts. -/
structure Part [MetricSpace L] (p : Set L) : Prop where
  closed : IsClosed p
  bot : ⊥ ∈ p
  top : ⊤ ∈ p
  sup : ∀ {x y}, x ∈ p → y ∈ p → x ⊔ y ∈ p
  inf : ∀ {x y}, x ∈ p → y ∈ p → x ⊓ y ∈ p

variable [Ranked L] [Ranked M] {G X Y : Type} [MeasurableSpace G] [MeasurableSpace X]
  [MeasurableSpace Y]

def Cells (p : Set L) (m : Meter L X) : Prop :=
  ∀ s, m.cell s ∈ p

theorem Cells.read {p : Set L} {m : Meter L X} (h : Cells p m) {n : Meter L Y} {f}
    (hr : m.Read n f) : Cells p n := by
  intro s
  by_cases hs : MeasurableSet s
  · rw [hr.cell_eq hs]; exact h _
  · rw [n.cell_not_meas hs, ← m.cell_empty]; exact h _

def Solution (a : G → X → X) (P : IndepPair L L M) (r : Meter M G) (q : Meter L X) : Prop :=
  r.Joint (q.onRight P) ∧
  (r.prod (q.onRight P)).Read (q.onLeft P) (fun x ↦ a x.1 x.2)

variable [Group G]

def Split (P : IndepPair L L M) (r : Meter M G) (u : Meter L G) : Prop :=
  (u.tensor u P).Read r (fun x ↦ x.1 * x.2⁻¹)

variable [TopologicalSpace G]

structure Action [TopologicalSpace X] (a : G → X → X) : Prop where
  continuous : Continuous (Function.uncurry a)
  one : ∀ x, a 1 x = x
  mul : ∀ g h x, a (g * h) x = a g (a h x)

/--
Given a core system of cuts and a smaller ("warm") system, any gauge
cells in the core are warm, for gauges transforming by the edge r.

In applications take core = range of a smaller lattice, and warm =
those core cuts with precompact motion orbit.
-/
structure Upgrade [MetricSpace L] (P : IndepPair L L M) (r : Meter M G)
    (core warm : Set L) : Prop where
  corePart : Part core
  warmPart : Part warm
  sub : warm ⊆ core
  cells : ∀ {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {a : G → X → X} {q : Meter L X},
    Action a → Solution a P r q → Cells core q → Cells warm q

variable [MetricSpace L] [RankMetric L] {p : Set L}

open MeasurableSpace hiding map_top map_inf

theorem Part.cells {m : Meter L X} (hp : Part p) {c : Set (Set X)}
    (hc : generateFrom c = ‹MeasurableSpace X›)
    (hs : ∀ s ∈ c, m.cell s ∈ p ∧ m.cell sᶜ ∈ p) : Cells p m :=
  m.all_cell_of_generateFrom hc _ hp.closed hp.bot hp.top hp.sup hp.inf hs

theorem Part.cells_real {m : Meter L ℝ} (hp : Part p)
    (hs : ∀ t, m.cell (Ici t) ∈ p) (hc : ∀ t, m.cell (Iio t) ∈ p) : Cells p m := by
  apply hp.cells (borel_eq_generateFrom_Ici ℝ).symm
  rintro _ ⟨t, rfl⟩
  exact ⟨hs t, by rw [compl_Ici]; exact hc t⟩

theorem Part.cells_prod {m : Meter L (X × Y)} (hp : Part p)
    (hx : Cells p m.fst) (hy : Cells p m.snd) : Cells p m := by
  apply hp.cells Meter.generateFrom_prod_cylinders
  rintro _ (⟨s, hs, rfl⟩|⟨s, hs, rfl⟩)
  · rw [← preimage_compl, ← m.cell_fst hs, ← m.cell_fst hs.compl]; exact ⟨hx _, hx _⟩
  · rw [← preimage_compl, ← m.cell_snd hs, ← m.cell_snd hs.compl]; exact ⟨hy _, hy _⟩

theorem Part.cells_pi {I : Type} {m : Meter L (I → X)} (hp : Part p)
    (hx : ∀ i, Cells p (m.map _ (measurable_pi_apply i))) : Cells p m := by
  apply hp.cells pi_eq_generateFrom_projections.symm
  rintro _ ⟨i, s, hs, rfl⟩
  let e := m.read_map _ (measurable_pi_apply i)
  rw [← preimage_compl, ← e.cell_eq hs, ← e.cell_eq hs.compl]
  exact ⟨hx i _, hx i _⟩

omit [Ranked L] [RankMetric L] in
theorem part_univ : Part (univ : Set L) :=
  ⟨isClosed_univ, trivial, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

variable [MetricSpace M] [RankMetric M] {ι : Type*}

/-- Cuts with totally bounded orbit under a system of motions. -/
def warm (f : ι → RankHom L M) : Set L :=
  {x | TotallyBounded (range fun i ↦ f i x)}

theorem Part.image [RankCC L] {f : RankHom L M} (hp : Part p) (hf : f.scale = 1) :
    Part (f '' p) where
  closed := by
    have i : Isometry f := Isometry.of_dist_eq fun _ _ ↦ by rw [f.dist_apply, hf, one_mul]
    exact i.isClosedEmbedding.isClosedMap _ hp.closed
  bot := ⟨_, hp.bot, map_bot _⟩
  top := ⟨_, hp.top, map_top _⟩
  sup := by rintro _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩; exact ⟨_, hp.sup hx hy, map_sup _ _ _⟩
  inf := by rintro _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩; exact ⟨_, hp.inf hx hy, map_inf _ _ _⟩

theorem Part.preimage (hp : Part p) (f : RankHom M L) : Part (f ⁻¹' p) where
  closed := hp.closed.preimage f.continuous
  bot := by rw [mem_preimage, map_bot]; exact hp.bot
  top := by rw [mem_preimage, map_top]; exact hp.top
  sup hx hy := by rw [mem_preimage, map_sup]; exact hp.sup hx hy
  inf hx hy := by rw [mem_preimage, map_inf]; exact hp.inf hx hy

private theorem tb_prod {α : Type*} [MetricSpace α] [CompleteSpace α] {s t : Set α}
    (hs : TotallyBounded s) (ht : TotallyBounded t) : TotallyBounded (s ×ˢ t) :=
  let c {s : Set α} (h : TotallyBounded s) : IsCompact (closure s) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨h.closure, isClosed_closure.isComplete⟩
  ((c hs).prod (c ht)).totallyBounded.subset (prod_mono subset_closure subset_closure)

theorem part_warm [RankCC M] {f : ι → RankHom L M} (hf : ∀ i, (f i).scale = 1) :
    Part (warm f) where
  closed := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
    obtain ⟨t, ht, hs⟩ := Metric.totallyBounded_iff.mp hy _ (half_pos hε)
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (hs (mem_range_self i))
    refine mem_iUnion₂.mpr ⟨z, hz, (dist_triangle _ _ _).trans_lt
      ((add_lt_add ?_ (Metric.mem_ball.mp hz')).trans_eq (add_halves ε))⟩
    rwa [(f i).dist_apply, hf, one_mul]
  bot := (finite_singleton ⊥).totallyBounded.subset (range_subset_iff.mpr fun _ ↦ map_bot _)
  top := (finite_singleton ⊤).totallyBounded.subset (range_subset_iff.mpr fun _ ↦ map_top _)
  sup {x y} hx hy := by
    apply ((tb_prod hx hy).image lipschitz_rk_sup.uniformContinuous).subset
    rintro _ ⟨i, rfl⟩
    exact ⟨(f i x, f i y), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, (map_sup (f i).toBoundedLatticeHom _ _).symm⟩
  inf {x y} hx hy := by
    apply ((tb_prod hx hy).image lipschitz_rk_inf.uniformContinuous).subset
    rintro _ ⟨i, rfl⟩
    exact ⟨(f i x, f i y), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, (map_inf (f i).toBoundedLatticeHom _ _).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge
