module

public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

private def spur (g : GLoc q) := (Subgroup.zpowers g).topologicalClosure

private lemma compact (g : GLoc q) : IsCompact (spur g : Set (GLoc q)) :=
  Subgroup.isClosed_topologicalClosure _ |>.isCompact

private lemma sits (g : GLoc q) : g ∈ spur g :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)

private lemma close_in {g x : GLoc q} (hx : x ∈ spur g) :
    x ∈ closure (Set.range fun n : ℕ => g ^ n) := by
  rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers]
  exact hx

lemma spread {P : GLoc q → Prop} {i} (hi : i ∈ inertia q)
    (hc : IsClosed {i | P i}) (h : ∀ (n : ℕ), ∀ w ∈ wild q, P (tau q ^ n * w)) :
    P i := by
  have hs : inertia q ≤ spur (tau q) ⊔ wild q := by
    refine inertia_generates q _ ?_ le_sup_right (Subgroup.mem_sup_left (sits _))
    rw [Subgroup.mul_normal]
    exact ((compact _).mul (isClosed_wild q).isCompact).isClosed
  have ht : i ∈ (↑(spur (tau q) ⊔ wild q) : Set (GLoc q)) := hs hi
  rw [Subgroup.mul_normal] at ht
  obtain ⟨x,hx,w,hw,rfl⟩ := Set.mem_mul.mp ht
  exact (hc.preimage (continuous_id.mul_const w)).closure_subset_iff.mpr
    (Set.range_subset_iff.mpr fun n => h n w hw) (close_in hx)

private lemma spur_disjoint {g : GLoc q} (hg : g ∈ spur (frob q)) (hi : g ∈ inertia q) :
    g = 1 := by
  ext x
  obtain ⟨d,hd,hx⟩ := gal_period _ (frob q) x
  let z := via q (zeta (q.val^d-1))
  have ht := tame_degree q hd
  have hz : IsPrimitiveRoot z _ := via_primitive q (level_ne_zero ht)
  obtain ⟨hp,hm⟩ := (froben_frob q).cycle hd hz
  obtain ⟨_,⟨n,rfl⟩,ex,ez⟩ := ((mem_closure_iff_frequently.mp (close_in hg)).and_eventually
    ((eventually_eval _ g x).and (eventually_eval _ g z))).exists
  dsimp only at ex ez
  rw [inertia_root q hi hz.pow_eq_one ht] at ez
  rw [← Nat.mod_add_div n d, pow_add, pow_mul, AlgEquiv.mul_apply, gal_pow_all hp] at ez
  have he : n % d = 0 := Classical.byContradiction fun h => hm _ (Nat.mod_lt _ hd) h ez
  rw [← ex, ← Nat.mod_add_div n d, he, zero_add, pow_mul, gal_pow_all hx]
  rfl

/-- A projection killing inertia and preserving the distinguished Frobenius. -/
lemma projection (q : Nat.Primes) :
    ∃ f : GLoc q →* GLoc q, Continuous f ∧ f (frob q) = frob q ∧
      (∀ g ∈ inertia q, f g = 1) ∧ ∀ g, g / f g ∈ inertia q := by
  let U := spur (frob q)
  have : CompactSpace U := isCompact_iff_compactSpace.mp (compact _)
  let a := (air q).comp U.subtype
  have ac : Continuous a := (continuous_air q).comp continuous_subtype_val
  have ai : Function.Injective a := (injective_iff_map_eq_one _).mpr fun g h =>
    Subtype.ext (spur_disjoint g.2 ((air_eq_one _).mp h))
  let F : U := ⟨_, sits _⟩
  have sur := MonoidHom.range_eq_top.mp (drift_generates q a.range
    (isCompact_range ac).isClosed ⟨F, (air_eq_drift q).mpr (froben_frob q)⟩)
  let e := MulEquiv.ofBijective a ⟨ai,sur⟩
  let b := e.symm.toMonoidHom.comp (air q)
  have eq (g) : a (b g) = air q g := e.apply_symm_apply _
  refine ⟨U.subtype.comp b, continuous_subtype_val.comp ?_,
    congrArg Subtype.val (ai (show a (b _) = a F from eq _)), fun g hg => ?_, fun g => ?_⟩
  · exact (ac.isClosedEmbedding ai).isEmbedding.continuous_iff.mpr
      ((continuous_air q).congr fun g => (eq g).symm)
  · rw [MonoidHom.comp_apply, show b g = 1 from ai (by rw [eq, map_one]; exact (air_eq_one q).mpr hg),
      map_one]
  · exact (air_eq_one q).mp (by rw [map_div, ← eq g]; exact div_self' _)
