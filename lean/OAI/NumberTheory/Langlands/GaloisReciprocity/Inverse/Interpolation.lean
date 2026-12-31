module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.ReductionRank
public import Mathlib.Topology.Separation.Hausdorff
public import OAI.NumberTheory.Langlands.ResRing

/-!
# Lift from finite approximations

Generic topological lemma and bounded-rank interpolation for local fields.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

section

variable {G I O : Type*} [TopologicalSpace G]
  [TopologicalSpace O] [CompactSpace O] {R : I → Type*}

open Topology

/-- Lifting from finite approximations, with no a priori compatibility
except on a dense set. -/
public theorem lift_dense
    (p : ∀ i, O → R i) (hp : ∀ i, IsLocallyConstant (p i))
    (hs : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (f : ∀ i, G → R i) (hf : ∀ i, IsLocallyConstant (f i))
    (hd : Dense {g | ∃ x, ∀ i, p i x = f i g}) :
    ∃ F : G → O, Continuous F ∧ ∀ i g, p i (F g) = f i g := by
  let : ∀ i, TopologicalSpace (R i) := fun _ => ⊥
  have : ∀ i, DiscreteTopology (R i) := fun _ => ⟨rfl⟩
  let a := fun x i => p i x
  let b := fun g i => f i g
  have ha : IsClosedEmbedding a :=
    (continuous_pi fun i => (hp i).continuous).isClosedEmbedding
      (fun x y h => hs x y (congrFun h))
  have hb : Continuous b := continuous_pi fun i => (hf i).continuous

  have hr (g : G) : ∃ x, a x = b g := by
    change g ∈ b ⁻¹' Set.range a
    apply closure_minimal _ (ha.isClosed_range.preimage hb) (hd g)
    rintro z ⟨x,hx⟩
    exact ⟨x,funext hx⟩
  choose F hF using hr
  refine ⟨F, ha.isInducing.continuous_iff.mpr ?_, fun i g => congrFun (hF g) i⟩
  rwa [show a ∘ F = b from funext hF]

end


variable {G : Type*} [TopologicalSpace G]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open integers

public theorem cosets_finite
    (d : integers K) (hd : d ≠ 0) :
    ∃ s : Finset (integers K), ∀ a, ∃ t ∈ s, ∃ b, a = t + d * b := by
  classical
  have h : 0 < ‖(d : K)‖ := norm_pos_iff.mpr (fun he => hd (Subtype.ext he))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (norm_uniformizer_lt_one K)
  choose r hr using reduce_surjective K n
  let hs := Set.finite_range r
  refine ⟨hs.toFinset, fun a => ?_⟩
  let t := r (reduce K n a)
  refine ⟨t, hs.mem_toFinset.mpr ⟨_,rfl⟩, ?_⟩
  have ht : reduce K n a = reduce K n t := (hr _).symm
  have hv : d ∣ a - t := by
    rw [integers.dvd_iff, ord_le_ord]
    change ‖(a : K) - t‖ ≤ _
    rw [← dist_eq_norm]
    exact (reduce_eq_iff_dist.mp ht).trans hn.le
  obtain ⟨b, hb⟩ := hv
  exact ⟨b, by rw [←hb, add_sub_cancel]⟩

/-- Geometric interpolation criterion (arithmetic hypotheses enter
through density). `L` can be the algebraic closure. Class property,
inertia invariance and prescribed values can then be transferred from
`f` to `F` via separatedness of the reductions. -/
public theorem interpolate
    [Mul G]
    {L : Type*} [Field L] (i : integers K →+* L)
    (f : ∀ k : ℕ+, G → ResRing K k)
    (hf : ∀ k, IsLocallyConstant (f k))
    (hd : Dense {g | ∃ x, ∀ k : ℕ+, reduce K k x = f k g})
    {n : ℕ}
    (hr : ∀ k : ℕ+,
      let S := Submodule.span (ResRing K k.val) (Set.range fun y x => f k (x*y))
      Finite S ∧ Nat.card S ≤ Nat.card (ResRing K k.val) ^ n) :
    ∃ F : G → integers K, Continuous F ∧
      (∀ (k : ℕ+) g, reduce K k (F g) = f k g) ∧
      Module.rank L (Submodule.span L (Set.range fun y x => i (F (x*y)))) ≤ n := by
  obtain ⟨F, hc, he⟩ := lift_dense (fun k : ℕ+ => reduce K k)
    (fun _ => isLocallyConstant_reduce K _)
    (fun _ _ h => eq_of_reduce_eq (fun k hk => h ⟨k,hk⟩)) f hf hd
  refine ⟨F,hc,he, rank_le_of_reductions i cosets_finite _ ?_⟩
  intro N
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt N (one_lt_resCard K)
  let k : ℕ+ := ⟨m+1,Nat.succ_pos _⟩
  refine ⟨_, inferInstance, reduce K k, reduce_surjective K k, ?_, ?_⟩
  · rw [ResRing.card]
    exact hm.trans (pow_lt_pow_right₀ (one_lt_resCard K) (Nat.lt_succ_self m))
  · simp only [he]
    exact hr k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
