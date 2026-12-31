module

import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.NumberTheory.Langlands.CompactLieBasic
public import OAI.NumberTheory.Langlands.LieInstance
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.NumberTheory.Langlands.MatLie.Realization
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Basic properties of compact Lie groups
-/

open scoped InnerProductSpace

public section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

open Topology

lemma IsMatrixLie.locallyPathConnectedSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsMatrixLie G] : LocallyPathConnectedSpace G := by
  let f (g : G) := Homeomorph.mulLeft g ∘ LieAlg.exp
  refine LocallyPathConnectedSpace.of_bases
    (p := fun _ ↦ (0 < ·)) (s := fun g r ↦ f g '' Metric.ball 0 r) ?_ ?_
  · intro g
    have h : Filter.map (f g) (𝓝 0) = 𝓝 g := by
      rw [show f g = _ from rfl, ← Filter.map_map, LieAlg.map_nhds_exp,
        (Homeomorph.mulLeft g).map_nhds_eq]
      simp
    rw [← h]
    exact Metric.nhds_basis_ball.map _
  · exact fun g r hr ↦
      ((convex_ball _ _).isPathConnected (Metric.nonempty_ball.mpr hr)).image
        ((Homeomorph.mulLeft g).continuous.comp LieAlg.continuous_exp)

lemma LieAlg.open_of_surjective [IsMatrixLie G] [IsMatrixLie H] (f : G →ₜ* H)
    (h : Function.Surjective (LieAlg.map f)) : IsOpenMap f := by
  have he : f ∘ exp = exp ∘ map f := funext fun x ↦ (exp_map _ _).symm
  have hl : IsOpenMap (map f) :=
    (map f).toLinearMap.toContinuousLinearMap.isOpenMap h
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  rw [← map_nhds_exp (G := G), Filter.map_map, he, ← Filter.map_map,
    hl.map_nhds_eq (continuous_map _).continuousAt, map_zero, map_nhds_exp]

lemma LieAlg.isOpen_range_iff [IsMatrixLie G] [IsMatrixLie H] (f : G →ₜ* H) :
    IsOpen (Set.range f) ↔ Function.Surjective (LieAlg.map f) := by
  constructor
  · intro h
    let S := f.toMonoidHom.range
    have he : IsOpen (S : Set H) := h
    have : LocallyCompactSpace S := he.locallyCompactSpace
    have ho := f.toMonoidHom.rangeRestrict.isOpenMap_of_sigmaCompact
      f.toMonoidHom.rangeRestrict_surjective
      (continuous_induced_rng.mpr f.continuous)
    exact map_surjective_of_open f (he.isOpenMap_subtype_val.comp ho)
  · exact fun h ↦ (open_of_surjective f h).isOpen_range

namespace IsCompactLie

lemma finite_connectedComponents (G : Type*) [Group G] [TopologicalSpace G]
    [IsCompactLie G] : Finite (ConnectedComponents G) := by
  have := IsMatrixLie.locallyPathConnectedSpace G
  infer_instance

variable [IsCompactLie G]

private noncomputable def size (X : Type*) [Group X] [TopologicalSpace X] : ℕ ×ₗ ℕ :=
  toLex (Module.finrank ℝ (LieAlg X), Nat.card (ConnectedComponents X))

open ConnectedComponents in
private lemma size_lt [IsCompactLie H] (f : G →ₜ* H)
    (hi : Function.Injective f) (hs : ¬ Function.Surjective f) : size G < size H := by
  let L := (LieAlg.map f).toLinearMap
  have hL := LieAlg.map_injective f hi
  unfold size
  rcases (LinearMap.finrank_le_finrank_of_injective (f := L) hL).lt_or_eq with h | h
  · exact Prod.Lex.left _ _ h
  rw [h]
  apply Prod.Lex.right
  have ho := LieAlg.open_of_surjective f
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) h).mp hL)
  have hc := f.continuous.isClosedMap
  have := IsMatrixLie.locallyPathConnectedSpace G
  have := IsMatrixLie.locallyPathConnectedSpace H
  let := Fintype.ofFinite (ConnectedComponents G)
  let := Fintype.ofFinite (ConnectedComponents H)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hu : Function.Surjective (ConnectedComponents.mk (α := G)) := Quotient.mk_surjective
  choose x hx using hu
  have sub {g : G} {y : H} (h : ConnectedComponents.mk (f g) = ConnectedComponents.mk y) :
      y ∈ f '' connectedComponent g := by
    have he : IsClopen (f '' connectedComponent g) := ⟨
      hc _ isClopen_connectedComponent.isClosed, ho _ isClopen_connectedComponent.isOpen⟩
    apply he.connectedComponent_subset (x := f g) ⟨g, mem_connectedComponent, rfl⟩
    rw [coe_eq_coe.mp h]
    exact mem_connectedComponent
  apply Fintype.card_lt_of_injective_not_surjective (fun c ↦ ConnectedComponents.mk (f (x c)))
  · intro c d e
    obtain ⟨u, hu, he⟩ := sub e
    rw [hi he] at hu
    exact (hx c).symm.trans ((coe_eq_coe.mpr (connectedComponent_eq hu)).trans (hx d))
  · intro surj
    apply hs
    intro y
    obtain ⟨c, e⟩ := surj (ConnectedComponents.mk y)
    obtain ⟨u, -, he⟩ := sub e
    exact ⟨u, he⟩

private lemma inst_sub (K : ClosedSubgroup G) : IsCompactLie K := by
  have := K.isClosed'
  exact inferInstanceAs (IsCompactLie K.toSubgroup)

instance : WellFoundedLT (ClosedSubgroup G) := by
  apply StrictMono.wellFoundedLT (f := fun K : ClosedSubgroup G ↦ size K)
  intro A B h
  have := inst_sub A
  have := inst_sub B
  let f : A →ₜ* B := ⟨Subgroup.inclusion h.le, continuous_induced_rng.mpr continuous_subtype_val⟩
  apply size_lt f (Subgroup.inclusion_injective h.le)
  intro surj
  apply h.not_ge
  intro g hg
  obtain ⟨a, ha⟩ := surj ⟨g, hg⟩
  rw [← show (a : G) = g from congrArg Subtype.val ha]
  exact a.2

lemma of_surjective [IsTopologicalGroup H] [T2Space H]
    (f : G →ₜ* H) (h : Function.Surjective f) : IsCompactLie H := by
  classical
  have := Function.Surjective.compactSpace f.continuous h
  let r (s : Finset (URep H)) :=
    MonoidHom.pi (fun X : s ↦ X.val.ρ)
  have hr (s) : Continuous (r s) := continuous_pi fun X ↦ X.val.continuous_ρ
  let K (s : Finset (URep H)) : ClosedSubgroup G :=
    ⟨((r s).comp f.toMonoidHom).ker,
      isClosed_eq ((hr s).comp f.continuous) continuous_const⟩
  obtain ⟨s, hs⟩ := wellFounded_lt.min_mem (Set.range K) (Set.range_nonempty _)
  have sub (X : URep H) : K s ≤ K (insert X s) := by
    have le : K (insert X s) ≤ K s := by
      intro g hg
      change r _ (f g) = 1 at hg ⊢
      exact funext fun i ↦ congrFun hg ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    by_contra hn
    apply wellFounded_lt.not_lt_min (Set.range K) (Set.mem_range_self (insert X s))
    rw [← hs]
    exact lt_of_le_not_ge le hn
  have hi : Function.Injective (r s) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro y hy
    by_contra hn
    obtain ⟨X, hX⟩ := exists_urep_separates hn
    obtain ⟨g, rfl⟩ := h y
    have he : r (insert X s) (f g) = 1 := sub X (show g ∈ K s from hy)
    exact hX ((congrFun he ⟨X, Finset.mem_insert_self ..⟩).trans X.ρ.map_one.symm)
  have := IsMatrixLie.of_alg_embedding (r s) ((hr s).isClosedEmbedding hi).isEmbedding
  exact IsLie.isCompactLie _

instance (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)] : IsCompactLie (G ⧸ N) :=
  of_surjective ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
    (QuotientGroup.mk'_surjective N)

end IsCompactLie

namespace LieAlg

variable [IsCompactLie G]

lemma norm_Ad (g : G) (x : LieAlg G) : ‖Ad g x‖ = ‖x‖ := by
  obtain ⟨R, e, hu⟩ := MatLie.exists_preferred G
  specialize hu (IsCompactLie.unitary_embedding G)
  rw [← e, ← e x, R.d_Ad, Matrix.frobenius_norm_mul_unitary _ (hu _),
    Matrix.frobenius_norm_unitary_mul (hu _)]

lemma inner_Ad_Ad (g : G) (x y : LieAlg G) : ⟪Ad g x, Ad g y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let e : LieAlg G →ₗᵢ[ℝ] LieAlg G :=
    ⟨(Ad g).toLieHom.toLinearMap, norm_Ad g⟩
  exact e.inner_map_map x y

lemma inner_lie (x y z : LieAlg G) : ⟪⁅x, y⁆, z⟫_ℝ = ⟪x, ⁅y, z⁆⟫_ℝ := by
  have hd := (hasDerivAt_Ad_exp y x).inner (𝕜 := ℝ) (hasDerivAt_Ad_exp y z)
  simp only [zero_smul, exp_zero, Ad_one, inner_Ad_Ad, ← lie_skew y x, inner_neg_left] at hd
  linarith [hd.unique (hasDerivAt_const ..)]

end LieAlg
end OAI.NumberTheory.Langlands
