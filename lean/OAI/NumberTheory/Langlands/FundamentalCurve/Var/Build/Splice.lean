module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Curtain


/-!
# Cash boards and plug transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

@[instance_reducible]
def roots (T : System t) (A : Shape) :
    Board T.d A.pos ((palette T).tray A) :=
  Board.batch A (fun _ ↦ (anchor T).board)

variable (c : Loom (palette T) A)

@[instance_reducible]
def spool : Board T.d c.pos (cash c) :=
  Board.fold (fun x ↦ x.stamp.pin.board) c

@[instance_reducible]
def pins : c.pos → Chip T A.pos :=
  fun j ↦ (c.lab j).stamp.chip.place (c.lab j).hook

lemma roots_good : (roots T A).Good (fun i _ ↦ root i) :=
  Board.Good.batch A _ (fun _ ↦ (anchor T).good)

lemma spool_good : (spool c).Good (fun i j ↦ (pins c j).layout i) :=
  Board.Good.batch _ _ (fun j ↦ (c.lab j).stamp.pin.slot.good)

/-- Curtain at assigned rows. -/
def bar := curtain (pins c) (ι := ι)

lemma relabel_bar (a : A.pos → ι) (b : c.pos → ι) (f : ι → κ) :
    (bar c a b).relabel f = bar c (f ∘ a) (f ∘ b) := relabel_curtain ..

lemma bar_pair (d : Loom (palette T) A) (a : A.pos → ι) (b : (c.pair d).pos → ι) :
    bar (c.pair d) a b = bar c a (b ∘ Sum.inl) ⊓ bar d a (b ∘ Sum.inr) :=
  curtain_split (pins (c.pair d)) a b

lemma le_bar (r : Rule T.d ι) (a : A.pos → ι) (b : c.pos → ι) :
    r ≤ bar c a b ↔
      ∀ j, r ≤ (c.lab j).stamp.chip.arm (a ∘ (c.lab j).hook) (b j) := by
  simp only [bar, le_curtain, pins, Chip.arm_place]

lemma bar_shift (f : A.pos ↪ B.pos) (a : B.pos → ι) (b) :
    bar (shiftL f c) a b = bar c (a ∘ f) b := by
  apply eq_of_forall_le_iff; intro r; rw [le_bar, le_bar]; rfl

lemma bar_iso {c d : Loom (palette T) A} (e : c.Iso d) (a : A.pos → ι) (b) :
    bar d a b = bar c a (b ∘ e) := by
  apply eq_of_forall_le_iff; intro r
  rw [le_bar, le_bar, ← e.equiv.forall_congr_right]
  refine forall_congr' fun j ↦ ?_
  rw [e.lab]; rfl

lemma pins_support (j k) (h : ((pins c j).ray k).wave ≠ 0) :
    k ∈ Set.range (c.lab j).hook := by
  by_contra n; apply h; rw [pins, Chip.place_off _ n]; rfl

lemma pins_active (j) : (pins c j).face.isSome = true :=
  (c.lab j).stamp.active

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
