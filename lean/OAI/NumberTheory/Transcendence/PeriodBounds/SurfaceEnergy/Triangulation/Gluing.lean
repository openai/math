module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Cuts

/-!
# InducedLatticeBounds

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Simultaneous, matched triangulations of any finite family of smooth
pieces with paired sides. Quotient by the side identifications literally:
it will be Hausdorff and obtained by sewing whole edges of the member meshes,
closed if the paired sides cover all boundaries.

Only the paired sides need be given, but you may have additional side
parameters to respect. For paired sides with the reverse identification,
we respect your given parameters too; for arbitrary smooth regular
identifications we respect reparameters putting them into this form.

`Plan`, `Glue`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

local notation "I" => Icc (0:ℝ) 1

structure Swatch where
  S : Type
  [topS : TopologicalSpace S]
  [t2 : T2Space S]
  c : Coordinates S
  U : Set S
  cut : Cutting c U
  T : Type
  [top : TopologicalSpace T]
  π : T → S
  piece : Piece U π
  tags : Set T
  finite : tags.Finite
  κ : Type
  [few : Finite κ]
  b : κ → ℝ → T
  sides : Sides c U π b
  positive (i) : PositiveSide c U π (b i)

attribute [instance] Swatch.topS Swatch.t2 Swatch.top Swatch.few

variable {A : Type}

structure Flip (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f I
  neg (s) : s ∈ I → derivWithin f I s < 0
  maps : MapsTo f I I
  zero : f 0 = 1
  one : f 1 = 0

structure Plan (A : Type) where
  w : A → Swatch
  active : Set (Σ a, (w a).κ)
  mate : active → active
  invol : Function.Involutive mate
  identify : active → ℝ → ℝ
  flip (k) : Flip (identify k)
  twice (k) : LeftInvOn (identify (mate k)) (identify k) I

namespace Plan
variable (P : Plan A)

abbrev Y := Σ a, (P.w a).T
abbrev K := Σ a, (P.w a).κ

def side (k : P.K) (s : ℝ) : P.Y := ⟨_, (P.w k.1).b k.2 s⟩

inductive seam : P.Y → P.Y → Prop where
  | step (k : P.active) (s) (hs : s ∈ I) :
      seam (P.side k s) (P.side (P.mate k) (P.identify k s))

abbrev X := Quot P.seam
abbrev q : P.Y → P.X := Quot.mk P.seam

def Complete : Prop :=
  ∀ a (t : (P.w a).T), (P.w a).π t ∉ (P.w a).U →
    ∃ k : P.active, (⟨a,t⟩ : P.Y) ∈ P.side k '' I

structure Centered (wind : P.K → ℝ → ℝ) : Prop where
  smooth (k) : ContDiff ℝ ∞ (wind k)
  pos (k s) : s ∈ I → 0 < deriv (wind k) s
  bij (k) : BijOn (wind k) I I
  zero (k) : wind k 0 = 0
  one (k) : wind k 1 = 1
  inactive (k) : k ∉ P.active → EqOn (wind k) id I
  simple (k) : EqOn (P.identify k) (fun s => 1-s) I → EqOn (wind k) id I
  matched (k s) : s ∈ I → P.identify k (wind k s) = wind (P.mate k) (1-s)

end Plan

structure Skirt (w : Swatch) (f : w.κ → ℝ → ℝ) (D : Set ℝ) where
  ι : Type
  [finite : Finite ι]
  M : Mesh ι
  p : ι → ℂ → w.T
  tri : FineTri w.c w.U w.π M p
  tags (t) : t ∈ w.tags → ∃ i j, p i (corner j) = t
  edge : w.κ × Gap D ↪ Edge ι
  rim (k) : edge k ∈ M.rim
  runs (k d s) : s ∈ I →
    let e := edge (k,d)
    p e.1 (M.side e s) = w.b k (f k (d.param s))

attribute [instance] Skirt.finite

structure Drawing (P : Plan A) where
  wind : P.K → ℝ → ℝ
  centered : P.Centered wind
  D : Set ℝ
  marks : Marks D
  rev : Gap D → Gap D
  invol : Function.Involutive rev
  mirror (d s) : 1 - d.param s = (rev d).param (1-s)
  skirt (a) : Skirt (P.w a) (fun i => wind ⟨a,i⟩) D

namespace Drawing
variable {P : Plan A} (r : Drawing P)

abbrev ι := Σ a, (r.skirt a).ι

abbrev includeEdge (a) (e : Edge (r.skirt a).ι) : Edge r.ι := (⟨a,e.1⟩,e.2)

def slot (k : P.K × Gap r.D) : Edge r.ι :=
  r.includeEdge k.1.1 ((r.skirt _).edge (k.1.2,k.2))

def face (i : r.ι) (z : ℂ) : P.Y := ⟨i.1, (r.skirt i.1).p i.2 z⟩

def sewnSlot (kd : P.active × Gap r.D) := r.slot (kd.1,kd.2)

def flipSlot (kd : P.active × Gap r.D) := (P.mate kd.1, r.rev kd.2)

structure Matched (N : Mesh r.ι) : Prop where
  neg (a i) : N.neg ⟨a,i⟩ = (r.skirt a).M.neg i
  rim (a e) : r.includeEdge a e ∈ N.rim ↔
    e ∈ (r.skirt a).M.rim ∧ r.includeEdge a e ∉ range r.sewnSlot
  twin (kd) : N.twin (r.sewnSlot kd) = r.sewnSlot (r.flipSlot kd)
  other (a e) : r.includeEdge a e ∉ range r.sewnSlot →
    N.twin (r.includeEdge a e) = r.includeEdge a ((r.skirt a).M.twin e)
  presents : N.Presents (fun i => P.q ∘ r.face i)
  closed : P.Complete → N.Closed
  t2 : T2Space P.X
  compact : CompactSpace P.X
  finite : Finite r.ι

end Drawing

universe u

structure SumRules (ι : A → Type) : Prop where
  fin : Finite (Sigma ι)
  tsum (f : Sigma ι → ℝ) : ∑' i, f i = ∑' a, ∑' i, f ⟨a,i⟩
  smooth (g : Cloth (Sigma ι)) : Cloth.Smooth g ↔ ∀ a, Cloth.Smooth (fun i => g ⟨a,i⟩)
  lip {X : Type u} [PseudoEMetricSpace X] (f : Sigma ι → ℂ → X) :
    (∃ L, FaceLip L f) ↔ ∀ a, ∃ L, FaceLip L (fun i => f ⟨a,i⟩)

structure GapInfo (D : Set ℝ) : Prop where
  fin : Finite (Gap D)
  image (d : Gap D) : d.param '' I = Icc d.lo d.hi
  cover : (⋃ d : Gap D, Icc d.lo d.hi) = I
  disjoint {x y : Gap D} : x ≠ y → x.hi ≤ y.lo ∨ y.hi ≤ x.lo

class Glue : Prop where
  draw {A : Type} [Finite A] (P : Plan A) : Nonempty (Drawing P)
  sew {A : Type} [Finite A] {P : Plan A} (r : Drawing P) : ∃ N, r.Matched N
  gaps {D} (m : Marks D) : GapInfo D
  sums {A : Type} [Finite A] (ι : A → Type) [∀ a, Finite (ι a)] : SumRules.{u} ι

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
