module
public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import OAI.Yamabe.Continuation.ConstrainedMaps
public import OAI.Yamabe.Continuation.PolynomialClasses
import OAI.Yamabe.Cohomology.GradedCommutation
import OAI.Yamabe.Cohomology.HomotopyInvariance
import OAI.Yamabe.Continuation.PathFibration
import OAI.Yamabe.Continuation.WangSequence

namespace OAI

/-!
# Path fibration as a clutching space

Use contractible stereo patches to trivialize a group extension
(split on such patches), making the two trivializations agree
at one point of the overlap.
-/

namespace Yamabe.Continuation.RationalCohomology.LoopCohomology

section

open Set

variable {G E F : Type} [TopologicalSpace G] [Group G]
  [TopologicalSpace E] [Group E] [IsTopologicalGroup E]
  [TopologicalSpace F]

private def chart0 (p : E →ₜ* G)
    {u : Set G} (s : C(u, E)) (hs : ∀ x, p (s x) = x) :
    ↥(p ⁻¹' u) ≃ₜ u × p.ker where
  toFun x :=
    (⟨p x, x.2⟩, ⟨x.val / s ⟨p x, x.2⟩, by
      change p _ = 1
      rw [map_div, hs]
      exact div_self' _⟩)
  invFun y := ⟨y.2.val * s y.1, by
    have : p y.2 = 1 := y.2.2
    simp [this, hs]⟩
  left_inv _ := Subtype.ext (div_mul_cancel _ _)
  right_inv y := by
    have : p y.2 = 1 := y.2.2
    simp [this, hs]
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def chart (p : E →ₜ* G) (k : p.ker ≃ₜ F)
    {u : Set G} (s : C(u, E)) (hs : ∀ x, p (s x) = x) :
    ↥(p ⁻¹' u) ≃ₜ u × F :=
  (chart0 p s hs).trans (.prodCongr (.refl u) k)

private theorem clutch (p : E →ₜ* G) (k : p.ker ≃ₜ F)
    (u v : Set G) (hu : IsOpen u) (hv : IsOpen v) (huv : u ∪ v = univ)
    [ContractibleSpace u] [ContractibleSpace v]
    (hw : SphereThickening 2 ↥(u ∩ v)) (b : ↥(u ∩ v))
    (s : C(u, E)) (hs : ∀ x, p (s x) = x)
    (t : C(v, E)) (ht : ∀ x, p (t x) = x) :
    Clutched E F := by
  let c := s ⟨b, b.2.1⟩ / t ⟨b, b.2.2⟩
  let r : C(v, E) := ⟨fun y => c * t y, by fun_prop⟩
  have hr (x) : p (r x) = x := by simp [r, c, hs, ht]
  let sw := s.comp (.inclusion (inter_subset_left (t := v)))
  have hsw (x) : p (sw x) = x := hs _
  have hagree (x : ↥(u ∩ v)) (hx : x = b) : sw x = r ⟨x, x.2.2⟩ := by
    subst x; exact (div_mul_cancel _ _).symm
  let U := chart p k s hs
  let V := chart p k r hr
  let W := chart p k sw hsw
  refine ⟨p ⁻¹' u, p ⁻¹' v, hu.preimage p.continuous, hv.preimage p.continuous,
    by rw [← preimage_union, huv, preimage_univ],
    ⟨fun x => (U x).2, U.continuous.snd⟩, ⟨fun x => (V x).2, V.continuous.snd⟩,
    ⟨_, _, inferInstance, U, fun _ => rfl⟩, ⟨_, _, inferInstance, V, fun _ => rfl⟩,
    _, _, hw, W, fun _ => rfl, b, fun x hx => ?_⟩
  refine congrArg k (Subtype.ext ?_)
  exact congrArg (x.val / ·) (hagree (W x).1 hx)

private theorem clutched_trail [IsTopologicalGroup G]
    (h : Nonempty (G ≃ₜ sphereEucl 3)) : Clutched (BasedPath G) (Loop G) := by
  obtain ⟨u, v, hu, hv, huv, cu, cv, hw⟩ := (SphereThickening.of_homeo h).cover_succ
  obtain ⟨b⟩ := hw.nonempty
  have j : Joined 1 b.val := by
    have aux (r : Set G) [ContractibleSpace r] (hone : 1 ∈ r) (hb : b.val ∈ r) :
        Joined (1 : G) b.val :=
      (PathConnectedSpace.joined (⟨1, hone⟩ : r) ⟨b.val, hb⟩).map continuous_subtype_val
    rcases show (1 : G) ∈ u ∪ v from huv.ge (mem_univ _) with e|e
    · exact aux u e b.2.1
    · exact aux v e b.2.2
  obtain ⟨s, hs⟩ := BasedPath.exists_section u b.val b.2.1 j
  obtain ⟨t, ht⟩ := BasedPath.exists_section v b.val b.2.2 j
  exact clutch BasedPath.endpoint Loop.equivKer.symm.toHomeomorph u v hu hv huv hw b s hs t ht

end

open Yamabe.Cohomology.AlexanderSpanier

private theorem hi : HomotopyInvariant := by
  intro X Y _ _ f g
  exact H.pull_homotopic

private theorem hc : GradedCommutative := by
  intro X _ a b ha hb
  rw [H.graded_comm ha hb]
  norm_num

public theorem sphere_cohom
    (n : ℕ) (hn : 0 < n) (X : Type) [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ sphereEucl n)) :
    ∃ x : H X, (cochainComplex X).ClassHasDegree n x ∧ x ≠ 0 ∧
      (∀ y : H X, (cochainComplex X).ClassHasDegree n y → ∃ c : ℚ, c • x = y) ∧
      (∀ k : ℤ, k ≠ n → k ≠ 0 → ∀ y : H X, (cochainComplex X).ClassHasDegree k y → y = 0) :=
  sphere hi hn h

public theorem poly_loop
    (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (hG : Nonempty (G ≃ₜ sphereEucl 3)) :
    ∃ x : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree 2 x ∧ ∀ k : ℤ,
      (∀ y : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree k y → x*y = 0 → y = 0) ∧
      (k+2 ≥ 1 → ∀ z : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree (k+2) z →
        ∃ y : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree k y ∧ x*y = z) := by
  have := hG.some.isEmbedding.metrizableSpace
  exact (clutched_trail hG).periodic hi hc

end Yamabe.Continuation.RationalCohomology.LoopCohomology

end OAI
