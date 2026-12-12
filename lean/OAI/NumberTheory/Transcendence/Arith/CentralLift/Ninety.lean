module

public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# A compact-action form of multiplicative Hilbert 90
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Filter Topology

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable [CompactSpace E]

omit [Algebra.IsAlgebraic F L] in
def spin : Gal(L/F) →* MulAut Lˣ where
  toFun g := Units.mapEquiv g.toMulEquiv
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

omit [Algebra.IsAlgebraic F L] in
@[simp] lemma spin_val (g : Gal(L/F)) (x : Lˣ) :
    (spin g x : L) = g x :=
  rfl

lemma ninety (π : E →* Gal(L/F)) (hc : Continuous π)
    (f : E → Lˣ) (hm : ∀ g h, f (g*h) = f g * spin (π g) (f h))
    (ho : ∀ᶠ g in 𝓝 (1 : E), f g = 1)
    (hk : ∀ g, π g = 1 → f g = 1) :
    ∃ a : Lˣ, ∀ g, f g = a / spin (π g) a := by
  classical
  have hop : IsOpen {g | f g = 1} := isOpen_iff_mem_nhds.mpr fun g (hg : f g = 1) => by
    have ht := (continuous_id'.const_mul g⁻¹).tendsto g
    rw [inv_mul_cancel] at ht
    filter_upwards [ht.eventually ho] with h hh
    rw [← mul_inv_cancel_left g h, hm, hh, map_one, mul_one, hg]
  have ha : IsClosed (π '' {g | f g = 1}ᶜ) :=
    hc.isClosedMap _ hop.isClosed_compl
  obtain ⟨K,hK,hsub⟩ := (krullTopology_mem_nhds_one_iff F L _).mp
    (ha.isOpen_compl.mem_nhds (by rintro ⟨g,hg,he⟩; exact hg (hk g he)))
  -- Embed as functions on the finite set of restrictions.
  let r (g : E) := (π g).toAlgHom.comp K.val
  let i := Set.rangeFactorization r
  let I := Set.range r
  choose s hs using (fun j : I => j.prop)
  have hs' (g : E) : f (s (i g)) = f g := by
    have h : π (g⁻¹ * s (i g)) ∈ K.fixingSubgroup := by
      rw [map_mul,map_inv]
      refine (K.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
      rw [AlgEquiv.mul_apply, show π (s (i g)) x = π g x from
        DFunLike.congr_fun (hs _) ⟨_,hx⟩]
      simp
    have h' : f (g⁻¹ * s (i g)) = 1 :=
      by_contra fun hn => hsub h ⟨_,hn,rfl⟩
    rw [← mul_inv_cancel_left g (s _),hm,h',map_one,mul_one]
  let a (x : K) := ∑ j : I, (f (s j) : L) * j.1 x
  obtain ⟨x,hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra! h
    have li : LinearIndependent L (fun j : I => (j.val : K → L)) :=
      (linearIndependent_monoidHom K L).comp
        (fun j : I => j.val.toMonoidHom) (fun j k e =>
          Subtype.ext (AlgHom.ext fun y => DFunLike.congr_fun e y))
    apply Units.ne_zero (f (s (i 1)))
    exact Fintype.linearIndependent_iff.mp li (fun j => f (s j)) (by
      ext y
      rw [Finset.sum_apply]
      exact h y) (i 1)
  refine ⟨Units.mk0 _ hx, fun g => eq_div_iff_mul_eq'.mpr (Units.ext ?_)⟩
  change (f g : L) * π g (a x) = a x
  let p (j : I) : I := i (g * s j)
  have hp (j : I) (y : K) : (p j).val y = π g (j.val y) := by
    change π (g * s j) y = _
    rw [map_mul,AlgEquiv.mul_apply,←hs]
    rfl
  have pinj : Function.Injective p := fun j k h =>
    Subtype.ext (AlgHom.ext fun y => (π g).injective (by rw [←hp,←hp,h]))
  unfold a
  rw [map_sum,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective p ((Finite.injective_iff_bijective).mp pinj))
    _ _ fun j => ?_
  change _ = (f (s (p j)) : L) * (p j).val x
  rw [hp,show p j = i (g * s j) from rfl,hs',hm,Units.val_mul, spin_val,map_mul, mul_assoc]

end OAI.NumberTheory.Transcendence.Arith.CentralLift
