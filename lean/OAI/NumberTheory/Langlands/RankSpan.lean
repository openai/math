module

public import OAI.NumberTheory.Langlands.RankHom
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Partial isomorphisms between ranked lattices

Intended use `GaloisReciprocity.Gr`: only an interval-complete visible part of a raw limiting
lattice
may survive to a chosen successor arithmetic. The visible locus has its own
ranked lattice structure; using it as an intermediate transfers structures such
as scores without having to work directly with closure operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Span with both legs rank-preserving. Represents a partial isomorphism between
complete ranked sublattices. -/
structure RankSpan (L R : Type*) [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice R] [BoundedOrder R] [Ranked R] where
  Mid : Type
  [midLattice : CompleteLattice Mid]
  [midRank : Ranked Mid]
  [midOK : CutOK Mid]
  src : RankHom Mid L
  dst : RankHom Mid R
  src_scale : src.scale = 1
  dst_scale : dst.scale = 1

namespace RankSpan

attribute [instance] midLattice midRank midOK
attribute [simp] src_scale dst_scale

variable {L R : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice R] [BoundedOrder R] [Ranked R]
  (s : RankSpan L R) {x : L}

theorem src_injective : Function.Injective s.src := s.src.injective (by simp)
theorem dst_injective : Function.Injective s.dst := s.dst.injective (by simp)

/-- Transportable element. -/
def Visible (x : L) : Prop := x ∈ Set.range s.src

theorem visible_src (u : s.Mid) : s.Visible (s.src u) := ⟨u, rfl⟩

theorem visible_bot : s.Visible ⊥ := ⟨⊥, map_bot s.src.toBoundedLatticeHom⟩
theorem visible_top : s.Visible ⊤ := ⟨⊤, map_top s.src.toBoundedLatticeHom⟩

/-- Lift back along the left leg if possible. -/
def lift (x : L) : s.Mid := Function.invFun s.src x

@[simp] theorem lift_src (u : s.Mid) : s.lift (s.src u) = u :=
  Function.leftInverse_invFun s.src_injective u

/-- Transport, junk off the visible part. -/
def send (x : L) : R := s.dst (s.lift x)

@[simp] theorem send_src (u : s.Mid) : s.send (s.src u) = s.dst u :=
  congrArg _ (s.lift_src u)

@[simp] theorem send_bot : s.send ⊥ = ⊥ := by simpa using s.send_src ⊥
@[simp] theorem send_top : s.send ⊤ = ⊤ := by simpa using s.send_src ⊤

variable {s} {y : L}

theorem Visible.src_lift (hx : s.Visible x) : s.src (s.lift x) = x :=
  Function.invFun_eq hx

theorem Visible.rk (hx : s.Visible x) : rk (s.send x) = rk x := by
  obtain ⟨u, rfl⟩ := hx
  simp

theorem Visible.le_iff (hx : s.Visible x) (hy : s.Visible y) :
    s.send x ≤ s.send y ↔ x ≤ y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [send_src, send_src, s.dst.le_iff_le (by simp), s.src.le_iff_le (by simp)]

theorem Visible.sup (hx : s.Visible x) (hy : s.Visible y) : s.Visible (x ⊔ y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u ⊔ v, map_sup s.src.toBoundedLatticeHom ..⟩

theorem Visible.inf (hx : s.Visible x) (hy : s.Visible y) : s.Visible (x ⊓ y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u ⊓ v, map_inf s.src.toBoundedLatticeHom ..⟩

theorem Visible.send_sup (hx : s.Visible x) (hy : s.Visible y) :
    s.send (x ⊔ y) = s.send x ⊔ s.send y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← map_sup, send_src, send_src, send_src, map_sup]

theorem Visible.send_inf (hx : s.Visible x) (hy : s.Visible y) :
    s.send (x ⊓ y) = s.send x ⊓ s.send y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← map_inf, send_src, send_src, send_src, map_inf]

theorem Visible.rdist (hx : s.Visible x) (hy : s.Visible y) :
    rdist (s.send x) (s.send y) = rdist x y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  simp

/-- Transportability is rank-closed. -/
theorem visible_of_approx (h : ∀ ε : ℝ, 0 < ε → ∃ y, s.Visible y ∧ rdist x y < ε) :
    s.Visible x := by
  let := Ranked.metricSpace s.Mid
  let := Ranked.metricSpace L
  have hi : Isometry s.src := isometry_iff_dist_eq.mpr fun a b => by
    change rdist (s.src _) _ = rdist _ _
    simp
  have : CompleteSpace s.Mid := completeSpace_iff_isComplete_univ.mpr (by
    simpa using RankCC.complete (⊥ : s.Mid) ⊤)
  exact hi.isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_iff.mpr h)

end RankSpan

end OAI.NumberTheory.Langlands
