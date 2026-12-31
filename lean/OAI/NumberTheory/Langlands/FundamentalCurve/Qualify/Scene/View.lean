module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Jet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Pad
public import OAI.NumberTheory.Langlands.RankedGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Approx

/-!
# Display of graded distances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v)
variable (W : R.N) (Z : Gate L) {A : R.N}

def View (e : Expr D A) (x : s.ι → ((R.ofN A).tensor (slot (amp t W C) Z)).Cut) : Prop :=
  ∃ y, s.Seen Z ((Pad.right A W).expr e) y ∧
    ∀ i, ((Pad.left A W).out t C Z).unpack (y i) = x i

theorem view_exhibit {Y} (h : Member D A Y) :
    s.View W Z (.leaf (.jet Y h)) (fun i => s.exhibit W Z i Y) :=
  ⟨_, s.seed Z (.leaf (.jet _ ((Pad.right A W).member h))), fun _ => rfl⟩

theorem view_fixed (X : NC A) :
    s.View W Z (.leaf (.fixed X)) (fun _ => (tRight _).sub X) :=
  ⟨_, s.seed Z (.leaf (.fixed ((Pad.right A W).pad X : NC (A ⊗ₒ W)))), fun _ =>
    ((Pad.left A W).extend (R.ofN C)).unpack_head
      ((Pad.left A W).unpack_head (Pad.unpack_left A W X) _) _⟩

variable {s W Z}

theorem Shows.view_tick [GermSpecAPI] {l : s.ι → (amp t W C).Label G} (showing : s.Shows l)
    (A) {f} (fit : f ≤ Z.1.profile) :
    s.View W Z (Scene.tick D A f)
      (fun i => (tLeft _).sub ((l i).slotK Z.1 Z.2 f)) :=
  ⟨_, (showing.tick Z fit).pad (Pad.left A W), fun _ => Pad.unpack_pad ..⟩

variable {a b e : Expr D A}

theorem View.dist_eq [GermSpecAPI] (hw : (R.ofN W).rank = 1)
    {x y} (h : s.View W Z a x) (k : s.View W Z b y) :
    ∀ᶠ i in s.F, dist (x i) (y i) = s.δ Z a b := by
  obtain ⟨x',h,hx⟩ := h
  obtain ⟨y',k,hy⟩ := k
  filter_upwards [h.dist_eq k] with i d
  erw [← hx, ← hy, Pad.unpack_dist, d, s.δ_pad, show (Pad.right A W).rank = 1 from hw,
    mul_one]

theorem View.grade {x y z}
    (hx : s.View W Z a x) (hy : s.View W Z b y) (hz : s.View W Z e z) :
    s.View W Z (e ⊓ b ⊔ a) (fun i => grCut (x i) (y i) (z i)) := by
  obtain ⟨_,a,ax⟩ := hx
  obtain ⟨_,b,bx⟩ := hy
  obtain ⟨_,c,cx⟩ := hz
  refine ⟨_, (c.inf b).sup a, fun i => ?_⟩
  rw [Pad.unpack_sup, Pad.unpack_inf, ax, bx, cx]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
