module

public import OAI.NumberTheory.Transcendence.Arith.Local.UnramAlgorithm
public import OAI.NumberTheory.Transcendence.ACF.Transfer
public import OAI.NumberTheory.Transcendence.Eff.Galois

/-!
# Effective unramifiedness

An explicit criterion uses integrality of the value and of the inverse of
each difference with a Galois conjugate.
-/

public section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Effective

lemma mem_unram_of_differences {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (x : qbar)
    (hx : ‖ι x‖ ≤ 1) (h : ∀ g : GQ, ‖ι (g x - x)⁻¹‖ ≤ 1) : ι x ∈ unram p := by
  refine (mem_unram _).2 fun g hg => ?_
  specialize h (resQ ι g)
  rw [map_inv₀, map_sub, resQ_apply, norm_inv, inv_le_one_iff₀] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (h.resolve_right (mem_inertia_iff_norm.mp hg _ hx).not_ge))

lemma UnramAlgorithm.assemblyStep [ACF.Transfer] [GQOrbit] : UnramAlgorithm := by
  have algo : Can (INPUT l : List qbar, FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      ∀ ι : qbar →+* Qpbar p, ∀ x ∈ l, ‖ι x‖ ≤ 1 ∧ ι x ∈ unram p) := by
    eff_intro l
    eff_obtain s hs ls hls := GQOrbit.orbit l
    · eff
    eff_obtain b hb := ACF.Transfer.spread_int
      (l ++ l.flatMap fun x => ls.flatten.map fun y => (y - x)⁻¹)
    · eff
    eff_use b
    · eff
    intro p hp ι x hx
    have hi := hb p hp ι x (List.mem_append_left _ hx)
    refine ⟨hi, mem_unram_of_differences ι x hi fun g => hb p hp ι _ ?_⟩
    have mem : l.map g ∈ ls := by
      beta_reduce at hls
      rw [← Multiset.mem_coe, hls]
      exact (hs _).mpr ⟨g, rfl⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr
      ⟨g x, List.mem_flatten.mpr ⟨_, mem, List.mem_map.mpr ⟨_, hx, rfl⟩⟩, rfl⟩⟩)
  refine ⟨algo, ?_⟩
  eff_intro K _ gen
  eff_obtain l hl := gen
  eff_obtain b hb := algo l
  · eff
  eff_use b
  · eff
  intro p hp ι g hg
  rw [mem_localGal, hl, mem_GK_genField]
  refine (List.map_eq_map_iff.mpr ?_).trans (List.map_id l)
  intro x hx
  apply ι.injective
  rw [resQ_apply]
  exact (mem_unram _).1 (hb p hp ι x hx).2 g hg

end OAI.NumberTheory.Transcendence.Arith.Local
