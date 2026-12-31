module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Hub
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.Offsets
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Early
public import OAI.NumberTheory.Langlands.AR.Shutter

/-!
# Rig for kit construction

The part of a finite-width chart needed here; each finite place has
a family of hubs at nodes removing its own digit only (or at zero
offset). These are wide enough, as we take the root width D to
infinity, to derive all collision laws.

A rig gives a specific kit (over the *same* arithmetic system),
eventually satisfying each test. There's no lossy comparison or
small-error rank identification at this stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open scoped Ac
open Filter Thick

variable {K P : GField}

structure Rig (r : Request K P) (_D : ℝ) {R : AR (weights P)} (S : R.Stationary) where
  row : Digits → R.C
  proj (ν μ : Digits) : Mor (row ν) (row μ)
  room (ν) (v : r.V) : R.Room S v.val (row ν)
  mark (ν) : StepProfile K.G → Sb (R.gen (row ν))
  digit (ν) : Nat.Primes → ℝ → Sb (R.gen (row ν))
  digits (ν) : Digits → Sb (R.gen (row ν))

namespace Rig

abbrev Fit (D : ℝ) (ν : Digits) := 0 ≤ ν ∧ ν.total ≤ D

def wide (D : ℝ) (ν : Digits) := D - ν.total

variable {r : Request K P} {D : ℝ} {R : AR (weights P)} {S : R.Stationary}
    (B : Rig r D S)

abbrev gen (ν μ) := R.gen.map (B.proj ν μ)

structure Law : Prop where
  flat : R.Flat
  rank {ν} (h : Fit D ν) : len R.G (R.gen (B.row ν)) = K.d * wide D ν
  self {ν} (h : Fit D ν) : B.gen ν ν = aid _
  trans {ν μ τ} (h : Fit D ν) (h' : Fit D μ) (h'' : Fit D τ) (h₁ : ν ≤ μ) (h₂ : μ ≤ τ) :
    B.gen ν μ ≫ₐ B.gen μ τ = B.gen ν τ
  epic {ν μ} (h : Fit D ν) (h' : Fit D μ) (hle : ν ≤ μ) : (B.gen ν μ).Epic
  ker {ν μ} (h : Fit D ν) (h' : Fit D μ) (hle : ν ≤ μ) :
    (B.gen ν μ).ker = B.digits ν (μ - ν)
  digits_sup {ν} (h : Fit D ν) {δ δ'} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    B.digits ν (δ ⊔ δ') = B.digits ν δ ⊔ B.digits ν δ'
  single {ν} (h : Fit D ν) (q) {w} (hw : 0 ≤ w) :
    B.digits ν (Finsupp.single q w) = B.digit ν q w
  d_digit {ν} (h : Fit D ν) (q) {w} (hw : 0 ≤ w) (hle : w ≤ wide D ν) :
    R.d _ (B.digit ν q w) = 0
  push_digit {ν μ} (h : Fit D ν) (h' : Fit D μ) (hle : ν ≤ μ)
      {q} (hq : μ q = ν q) {w} (hw : 0 ≤ w) (hw' : w ≤ wide D μ) :
    (B.gen ν μ).push (B.digit ν q w) = B.digit μ q w
  mono_mark {ν} (h : Fit D ν) {x y} (hy : Admit r D y) (hle : x ≤ y) :
    B.mark ν x ≤ B.mark ν y
  push_mark {ν μ} (h : Fit D ν) (h' : Fit D μ) (hle : ν ≤ μ) (x) :
    (B.gen ν μ).push (B.mark ν x) = B.mark μ x
  hub {ν} (h : Fit D ν) (v : r.V) :
    Hub r D (wide D ν) (B.room ν v) (B.mark ν) (B.digit ν) (B.digits ν)

abbrev target (v : r.V) (s w : ℝ) (J : Band K.G) :=
  B.mark (r.spur D v s) (J.profile w)

/-- Building jets as shutters at hubs, all maps via chart projections. -/
@[implicit_reducible] def kit : Kit R (fun v : r.V => v.val) r.A K.G where
  row x := B.row (r.node D x)
  shrink _ _ := B.proj _ _
  mark _ w J := B.mark _ (J.profile w)
  jets v := {
    jet s w J := R.shutter v.val (B.target v s w J)
    send _ _ _ _ _ _ := R.beam _ _ _ (B.proj _ _)
    emit _ _ _ _ := R.flash _ _ (B.proj _ _)
  }

end Rig

namespace Rig

variable {r : Request K P} {I : Type} (F : Filter I)
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    (B : ∀ i, Rig r (D i) (S i))

structure Wave : Prop where
  grow : Tendsto D F atTop
  law i : (B i).Law

structure Ready : Prop where
  valid : Kit.EarlyValid F (fun i => (B i).kit) r.world K.d S
  wild v : PlaceDiagram.EarlyWild F (fun i => (B i).kit.loc v)
    r.world v (r.phase v.val) K.d

end Rig

def RigThm : Prop :=
  ∀ {K P : GField} {r : Request K P} {I : Type} {F : Filter I}
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    {B : ∀ i, Rig r (D i) (S i)}, Rig.Wave F B → Rig.Ready F B

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
