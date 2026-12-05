module
public import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Gauge.Conjugation

namespace OAI

/-!
# Degree of two regular orbits
-/

set_option autoImplicit false

namespace Yamabe.Fredholm.Monopoles

open Gauge Degree Manifolds Set Function

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {K : Set X}
    {u : X ≃L[ℝ] X} {v : Y ≃L[ℝ] Y} {w : Lie G ≃L[ℝ] Lie G}

public theorem degree_two_orbits (hf : FredholmEquation a b f 0) (ho : Orientable a b f)
    (hK : Degree.IsolatedLocus a f K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hd : a.orbitProjection x ≠ a.orbitProjection y)
    (he : ∀ z ∈ K, a.orbitProjection x = a.orbitProjection z ∨ a.orbitProjection y = a.orbitProjection z)
    (hr : (linearization a f x).D.ker ≤ (linearization a f x).L.range)
    (hi : OperatorPair.Iso (linearization a f x) (linearization a f y) u v w)
    (hp : ∀ o, ContinuousOrientation a f o →
      OperatorPair.isoTransport (linearization a f x) (linearization a f y) u v w (o x) = o y) :
    Degree.absoluteDegree a b f K = 2 := by
  obtain ⟨o, hc⟩ := hf.exists_orient
  have hv := hf.valid ho hc hK
  have hx' := ((hv.linearization_free hx).surjective_iff (hf.index x)).mpr (fun _ h => hr h)
  have hy' := hi.surjective hx'
  have hreg : RegularZero f K := by
    intro z hz
    rcases he z hz with h | h
    · obtain ⟨g, rfl⟩ := a.q_eq_q.mp h
      exact (hf.equiv.iso g x).surjective hx'
    · obtain ⟨g, rfl⟩ := a.q_eq_q.mp h
      exact (hf.equiv.iso g y).surjective hy'
  have hw : weight a f o y = weight a f o x := by
    unfold weight
    rw [← hp o hc, hi.crossSign_isoTransport (hv.linearization_free hx) (hf.index x) hx']
  have hs : Set.BijOn a.orbitProjection {x, y} (a.orbitProjection '' K) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro z (rfl|rfl)
      · exact ⟨_, hx, rfl⟩
      · exact ⟨_, hy, rfl⟩
    · rintro z (rfl|rfl) t (rfl|rfl) h
      · rfl
      · exact (hd h).elim
      · exact (hd h.symm).elim
      · rfl
    · rintro _ ⟨z, hz, rfl⟩
      rcases he z hz with h | h
      · exact ⟨x, by simp, h⟩
      · exact ⟨y, by simp, h⟩
  have hxy : x ≠ y := fun h => hd (congrArg a.orbitProjection h)
  rw [hf.absoluteDegree_eq ho hK hc, hv.degree_eq hreg, hv.signedCount_eq hreg hs,
    finsum_mem_pair hxy, hw, ← two_mul, Int.natAbs_mul]
  have unit : (weight a f o x).natAbs = 1 := by
    apply Int.ofNat_inj.mp
    simpa using abs_weight a f o x
  rw [unit]
  rfl

end Yamabe.Fredholm.Monopoles

end OAI
