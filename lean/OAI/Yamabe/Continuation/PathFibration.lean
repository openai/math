module
public import OAI.Yamabe.Continuation.ConstrainedMaps
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Tactic.Linarith

namespace OAI

/-!
# Path fibrations of topological groups

The trail (path) space is contractible. Evaluation has local sections on
the path component under local contractibility. Strong local
contractibility also transfers to the loop group; contractions do not need
to fix 1 if we whisker on both sides by the path of 1. Since the basis
from `StronglyLocallyContractibleSpace` can use non-open contractible sets,
we state existence of sections on these sets too.
-/

public section
noncomputable section

namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace Topology Set unitInterval

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

namespace BasedPath

instance : ContractibleSpace (BasedPath G) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨1, ContinuousMap.Homotopic.symm ?_⟩
  let F (t : I) (f : BasedPath G) : BasedPath G :=
    ⟨⟨fun s => f (min t s), (RelativeMap.continuous f).comp (continuous_const.min continuous_id')⟩, by
      rintro _ rfl
      change f (min t 0) = 1
      simp⟩
  refine ⟨⟨⟨fun p => F p.1 p.2, ?_⟩, fun f => RelativeMap.ext fun s => ?_, fun f => RelativeMap.ext fun s => ?_⟩⟩
  · exact RelativeMap.continuous_of_uncurry
      (show Continuous (fun p : (I × BasedPath G) × I => p.1.2 (min p.1.1 p.2))
       from continuous_fst.snd.eval (continuous_fst.fst.min continuous_snd))
  · change f (min 0 s) = 1
    simp
  · change f (min 1 s) = f s
    rw [min_eq_right (show s ≤ 1 from s.property.2)]

theorem exists_section (u : Set G) [ContractibleSpace u] (g : G) (hgu : g ∈ u)
    (hg : Joined 1 g) : ∃ s : C(u, BasedPath G), ∀ x : u, endpoint (s x) = x := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic u
  have hga : Joined (1 : G) a :=
    hg.trans ((PathConnectedSpace.joined ⟨g, hgu⟩ a).map continuous_subtype_val)
  obtain ⟨p⟩ := hga
  let s (x : u) : BasedPath G :=
    ⟨⟨fun t => p t * (a : G)⁻¹ * (H.symm (t, x) : G), by fun_prop⟩, by
      rintro _ rfl
      simp⟩
  refine ⟨⟨s, RelativeMap.continuous_of_uncurry ?_⟩, fun x => ?_⟩
  · simp only [s, RelativeMap.mk_apply, ContinuousMap.coe_mk]
    fun_prop
  · simp [s]

theorem exists_local_section [StronglyLocallyContractibleSpace G] (g : G)
    (hg : Joined 1 g) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∃ s : C(U, BasedPath G), ∀ x : U, endpoint (s x) = x := by
  obtain ⟨u, hu, hu'⟩ := (contractible_basis g).ex_mem
  obtain ⟨s, hs⟩ := exists_section u g (mem_of_mem_nhds hu) hg
  exact ⟨interior u, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu,
    s.comp (.inclusion interior_subset), fun x => hs _⟩

end BasedPath

namespace Loop

/- Whisker: as t goes from 0 to 1 the loop argument s is
reparametrized by shift(t, s); on the two whiskers it equals 0 or 1,
and there we taper the contraction time via time(t, s). -/

private def shift : C(I × I, I) :=
  ⟨fun p => projIcc 0 1 zero_le_one ((p.2 : ℝ) + p.1 * (2 * (p.2 : ℝ) - 1)), by fun_prop⟩

private def time : C(I × I, I) :=
  ⟨fun p => min p.1 (projIcc 0 1 zero_le_one (min (3 * (p.2 : ℝ)) (3 - 3 * (p.2 : ℝ)))),
    by fun_prop⟩

private theorem left (t : I) : shift (t, 0) = 0 ∧ time (t, 0) = 0 := by
  simp [shift, time, projIcc_eq_zero, t.property.1]

private theorem right (t : I) : shift (t, 1) = 1 ∧ time (t, 1) = 0 := by
  simp [shift, time, projIcc_eq_one, t.property.1]

private theorem beginning (s : I) : shift (0, s) = s ∧ time (0, s) = 0 := by
  simp [shift, time]

private theorem finish (s : I) : shift (1, s) = 0 ∨ shift (1, s) = 1 ∨ time (1, s) = 1 := by
  simp only [shift, time, ContinuousMap.coe_mk, show ((1 : I) : ℝ) = 1 by rfl,
    one_mul, projIcc_eq_zero, projIcc_eq_one]
  by_cases h : (s : ℝ) + (2 * s - 1) ≤ 0
  · exact .inl h
  right
  by_cases h' : 1 ≤ (s : ℝ) + (2 * s - 1)
  · exact .inl h'
  right
  rw [projIcc_eq_one.mpr (by exact le_min (by linarith) (by linarith)), min_self]

private def stays (U : Set G) : Set (Loop G) :=
  {f | ∀ s, f s ∈ U}

/-- If U contains 1 and is contractible then so is the space of loops
lying in U. We cannot assume the contraction fixes 1, so use whiskers. -/
private theorem contractible_stays (U : Set G) (h : 1 ∈ U) [ContractibleSpace U] :
    ContractibleSpace (stays U) := by
  let e : stays U := ⟨1, fun _ => h⟩
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic U
  let F (t : I) (f : stays U) (s : I) : U :=
    H (time (t, s), ⟨f.1 (shift (t, s)), f.2 _⟩)
  have hF : Continuous fun p : (I × stays U) × I => F p.1.1 p.1.2 p.2 := by
    unfold F
    refine H.continuous.comp ((by fun_prop : Continuous
      (fun p : (I × stays U) × I => time (p.1.1, p.2))).prodMk (Continuous.subtype_mk ?_ _))
    exact (continuous_subtype_val.comp continuous_fst.snd).eval (by fun_prop)
  let endo (t : I) (f : stays U) : stays U := by
    refine ⟨⟨⟨fun s => F t f s,
      continuous_subtype_val.comp (hF.comp ((continuous_const (y := (t, f))).prodMk
        continuous_id))⟩, ?_⟩,
      fun s => (F t f s).property⟩
    rintro _ (rfl | rfl)
    · simp [F, (left t).1, (left t).2]
    · simp [F, (right t).1, (right t).2]
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨endo 1 e,
    ⟨⟨⟨fun p => endo p.1 p.2,
      (RelativeMap.continuous_of_uncurry (continuous_subtype_val.comp hF)).subtype_mk _⟩,
      fun f => Subtype.ext (RelativeMap.ext fun s => ?_),
      fun f => Subtype.ext (RelativeMap.ext fun s => ?_)⟩⟩⟩
  · change (F 0 f s : G) = f.1 s
    simp [F, (beginning s).1, (beginning s).2]
  · change (F 1 f s : G) = F 1 e s
    rcases finish s with h | h | h <;> simp [F, h]

variable [StronglyLocallyContractibleSpace G]

private theorem basis_one :
    (𝓝 (1 : Loop G)).HasBasis (fun U : Set G => U ∈ 𝓝 (1 : G) ∧ ContractibleSpace U)
      stays := by
  have b := RelativeMap.isEmbedding_val.basis_nhds (x := (1 : Loop G))
    (contractible_basis (1 : G)).nhds_continuousMapConst
  refine b.to_hasBasis' ?_ ?_
  · rintro ⟨K, U⟩ h
    exact ⟨U, h.2, fun f hf t _ => hf t⟩
  · intro U h
    exact b.mem_iff.mpr ⟨(univ, U), ⟨isCompact_univ, h⟩, fun _ hf t => hf (mem_univ t)⟩

instance : StronglyLocallyContractibleSpace (Loop G) := by
  let e (f : Loop G) := Homeomorph.mulLeft f⁻¹
  refine .of_bases (p := fun _ U => U ∈ 𝓝 (1 : G) ∧ ContractibleSpace U)
    (s := fun f U => e f ⁻¹' stays U) ?_ ?_
  · intro f
    apply (e f).isEmbedding.basis_nhds
    rw [show e f f = 1 from inv_mul_cancel f]
    exact basis_one
  · rintro f U ⟨h, _⟩
    refine ((e f).isEmbedding.homeomorphOfSubsetRange
      (s := stays U) (fun _ _ => (e f).surjective _)).contractibleSpace_iff.mpr ?_
    exact contractible_stays U (mem_of_mem_nhds h)

end Loop
end Yamabe.Continuation.RationalCohomology

end

end

end OAI
