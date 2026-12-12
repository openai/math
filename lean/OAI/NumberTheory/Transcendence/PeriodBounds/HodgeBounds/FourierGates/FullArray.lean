module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LocalTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Innovation

/-!
# Halo: interpreting optical arrays in full

Sample fan certificates on the amplified completion. Also in
continuous families, at varying phases; and tensoring with a
passive state (including the innovation metric identity).

Bracketing convention: samples of e branches are summed by direct
sum on e, then direct sum over samples. Thus before Fourier we have
a direct array for purposes of windowing, with the choice of samples
indexing the outer blocks. With a passive factor, for convenience
we keep it on the right, bracketing the other factors together before
tensoring with the passive.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch Circuit Window Pitch.Stock Filter Topology

variable {ι K : Type} [Field K] [OperatorBounds] [Stabilize.{1,1}]
variable {F : Pod ι} {c : Pitch F}

namespace PrescribedBranch

variable (a : PrescribedBranch K) (w : Board ι)
variable {X : Safe F.C.mood} {s : c.Stock}

abbrev Tile (F : Pod ι) := F.safe a.array
abbrev Layers (T : Type*) := Index w.all → Index (a.array (ι := ι)) → T

/-- Two-level array with given columns. -/
def Shell (x : a.Layers w (s.P X))
    (y : s.P (w.Belt F ◇ a.Tile F ◇ X)) : Prop :=
  ∃ g, (∀ l, ArrayOf (a.Tile F) (x l) (g l)) ∧ ArrayOf (w.Belt F) g y

abbrev Lists := Fin a.d → Spin

/-- Phases for sample/branch, allowing branch permutation at each
cloud index. -/
def band (t : ι → Spin) (ω : Circle)
    (π : ι → Equiv.Perm (Fin a.d))
    (i) (l : w.all i) : a.Lists :=
  fun j => a.ang w ω (t i) i l (π i j)

abbrev tops (u : Ultrafilter ι) (θ : Spin) (ω : Circle)
    (π : ι → Equiv.Perm (Fin a.d)) : a.Layers w Spin :=
  fun l j => a.angLim w u ω θ l (fun i => π i (j i))

/-- Construction as nested direct sums on the branch and sample
registers, by continuous arrays (Lemma 12.1). -/
def Garden (f : Spin → s.P X) (z : ∀ i, w.all i → a.Lists)
    (y : s.P (w.Belt F ◇ a.Tile F ◇ X)) : Prop :=
  ∃ g : a.Lists → s.P (a.Tile F ◇ X), Continuous g ∧
    (∀ θ, ArrayOf (a.Tile F) (pick F.b.U _ (fun _ => θ) f) (g θ)) ∧
    ArrayOf (w.Belt F) (pick F.b.U _ z g) y

variable (s X)

structure Glow : Prop where
  unique {x} {y z : s.P (w.Belt F ◇ a.Tile F ◇ X)} :
    a.Shell w x y → a.Shell w x z → y = z
  band_limit {t θ} (h : Tendsto t F.b.U (𝓝 θ)) (ω π l j) :
    Tendsto (fun i => a.band w t ω π i (l i) (j i)) F.b.U
      (𝓝 (a.tops w F.b.U θ ω π l j))
  garden {f : Spin → s.P X} (hf : Continuous f)
      {t θ} (h : Tendsto t F.b.U (𝓝 θ)) (ω π y) :
    a.Garden w f (a.band w t ω π) y ↔
      a.Shell w (fun l j => f (a.tops w F.b.U θ ω π l j)) y
  passive {x} {y : s.P (w.Belt F ◇ a.Tile F ◇ X)} (k : a.Shell w x y)
      {r u : c.Stock} (h : Couple s r u) {Y : Safe F.C.mood} (z : r.P Y) :
    ∃ g, (∀ l, ArrayOf (a.Tile F) (fun j => h.tensor (x l j) z)
      ((table F.C c.l).gate assocG (g l))) ∧ ArrayOf (w.Belt F) g (h.attach y z)
  cancel {r u : c.Stock} (h : Couple s r u) {Y : Safe F.C.mood} (z : r.P Y)
      (y y' : s.P (w.Belt F ◇ a.Tile F ◇ X)) (p) :
    dist (w.I p (h.attach y z)) (w.I p (h.attach y' z)) =
      dist (w.I p y) (w.I p y')

end PrescribedBranch

namespace Optic

variable {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}

/-- Parser for the Fan predicate and for innovation. -/
structure Viewfinder (o : Optic F a w X) (s : c.Stock)
    (x : a.Layers w (F.H X))
    (y : s.P (w.Belt F ◇ a.Tile F ◇ F.safe X)) : Prop where
  shell : a.Shell w (fun l j => s.solo (x l j)) y
  modes : w.modes y = s.solo o.A
  scan : ∃ z, w.I w.mid y = s.solo z ∧ z.toCell = o.I
  gauge : o.gauge = dist (w.I w.mid y)
    (s.copies _ (s.copies _ (s.solo o.D)))

end Optic

structure Halo : Prop where
  glow {K ι : Type} [Field K] [OperatorBounds] [Stabilize.{1,1}]
      {F : Pod ι} {c : Pitch F}
      (a : PrescribedBranch K) (w : Board ι) (s : c.Stock) (X : Safe F.C.mood) :
    Cheap F.W.toPace w.all →
    Cheap F.W.toPace a.array →
    a.Glow w X s
  parser {K ι : Type} [Field K] [OperatorBounds] [Stabilize.{1,1}]
      {F : Pod ι} {c : Pitch F}
      {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
      (s : c.Stock) (o : Optic F a w X) (x : a.Layers w (F.H X)) :
    Cheap F.W.toPace w.all →
    Cheap F.W.toPace a.array →
    Fan (F.ok (X := a.array.prod X))
      (fun l j => (x l j).toCell) o.A.toCell →
      ∃ y, o.Viewfinder s x y

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
