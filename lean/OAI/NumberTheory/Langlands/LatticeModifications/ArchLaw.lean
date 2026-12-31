module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.MeshSwitch
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage

/-!
# Archimedean mesh input

Comparisons over an offset cube, using physical coordinates on tiny tiles.
For upper bounds we control the distance of whole directions after an
offset change. For lower bounds we estimate distances after an initial
period of playing. Here only certain scanner rows need to be controlled,
and their input trajectories only need to agree on positive duration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Mesh

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
  {p : Nat.Primes} {m : Micro}

structure RealPair (x : Chip) (ℓ : ℝ) (g h : Offset S.n F)
    {l : m.Leaf} (T U : S.chassis.Songs p m l) : Prop where
  left : g ∈ (S.chartAt x.style).cube ℓ
  right : h ∈ (S.chartAt x.style).cube ℓ
  input_left (r) : (T r).Sane ∧ (T r).Bounded m.coarse
  input_right (r) : (U r).Sane ∧ (U r).Bounded m.coarse
  fully (r) : (T r).Fully (U r) (S.move (S.chassis.summand m l r) (h⁻¹*g))

def watch : S.chassis.ScannerRow → Prop
  | .inl _ => True
  | .inr none => True
  | _ => False

structure RealArray (x : Chip) (ℓ B : ℝ) {A : Type} (g : A → Offset S.n F)
    (T : A → S.chassis.Songs p m none) : Prop where
  mem (i) : g i ∈ (S.chartAt x.style).cube ℓ
  input (i r) : watch S r → (T i r).Sane ∧ (T i r).Bounded m.coarse
  det (i) : (T i (.inr none)).Bounded B
  see (i j r) : watch S r → ∃ d > 0, (T i r).See (T j r)
    (S.move (S.chassis.summand m none r) ((g j)⁻¹ * g i)) d

end Mesh

namespace Fleet

open CategoryTheory.Langlands

open scoped Ac
open Filter Mesh

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} (f : Fleet R p)

structure ArchEst {F : Type} [Field F] [NumberField F]
    (S : FieldSetup F) (x : Chip) (m : Micro) (ℓ B : ℝ)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] (D : Vox R p C) :
    Prop where
  gentle {l : m.Leaf} {g h} {T U : S.chassis.Songs p m l} (hp : RealPair S x ℓ g h T U)
      (a : Offset S.n F) (hg : a * g ∈ S.chart.cube (ArchGrid.spot m))
      (hh : a * h ∈ S.chart.cube (ArchGrid.spot m)) :
    Gentle x
      (ArchGrid.coord (f.gears S.chassis) x m S.chart (a * g))
      (ArchGrid.coord (f.gears S.chassis) x m S.chart (a * h))
      (D.vibe T) (D.vibe U)
  worker (hs : ℓ ≤ Real.exp (-(m.lg ^ 7)))
      {w : m.Worker} {g h} {T U : S.chassis.Songs p m (some w)}
      (hp : RealPair S x ℓ g h T U) :
    Gentle x 0 0 (D.vibe T) (D.vibe U)
  sharp {A : Type} {g} {T : A → S.chassis.Songs p m none} (ha : RealArray S x ℓ B g T)
      (i j : A) (a : Offset S.n F) (hi : a * g i ∈ S.chart.cube (ArchGrid.spot m))
      (hj : a * g j ∈ S.chart.cube (ArchGrid.spot m)) :
    Sharp x
      (ArchGrid.coord (f.gears S.chassis) x m S.chart (a * g i))
      (ArchGrid.coord (f.gears S.chassis) x m S.chart (a * g j))
      (D.vibe (T i)) (D.vibe (T j))
  separates {A : Type} {g} {T : A → S.chassis.Songs p m none}
      (ha : RealArray S x ℓ B g T) (i : A) :
    let z := fun i => ArchGrid.coord (f.gears S.chassis) x m S.chart (g i)
    Separates x (D.vibe (T i))
      ((fun j => D.vibe (T j)) '' {j | m.M ^ (0.28 : ℝ) ≤ ‖z i - z j‖})

/-- Archimedean estimates uniformly across a fleet. -/
def ArchLaw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (S : FieldSetup F), S.OkLie →
    ∀ (x : Chip) {B : ℝ}, 0 < B → ∀ᶠ m in comap Micro.M atTop,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C),
        f.has D → ∀ {ℓ}, ArchGrid.Wide x m ℓ → f.ArchEst S x m ℓ B D

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
