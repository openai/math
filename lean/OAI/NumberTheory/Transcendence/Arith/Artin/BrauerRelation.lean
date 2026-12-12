module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerGroup
public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerPush
public import OAI.NumberTheory.Transcendence.Arith.Artin.Decompose

/-!
# A local-prime relation for Brauer induction

Fix g and p. Write g = z*gₚ with z = g^(p^k) using an idempotent
power map. In the centralizer C of z, consider the permutation
character ψ on cosets of a Sylow p-subgroup P. Then ψ(gₚ) is
a natural number prime to p (fixed points modulo p).

The translate x ↦ ψ(z⁻¹*x) can be made as an integral-coefficient
combination of characters induced from nilpotent subgroups. Indeed,
induce via P·Z(C) and use the scalar action of z on its irreducibles.
Coefficients are algebraic integers (roots of unity times natural numbers).
Induce on to G; the value at g is just ψ(gₚ), since among conjugates
t⁻¹*g*t, the support needs (t⁻¹*g*t)^(p^k)=z, or t ∈ C.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k] [IsAlgClosed k]

def FromNil (A : Artin k G) : Prop :=
  ∃ (H : Subgroup G) (_ : Group.IsNilpotent H) (W : Artin k H),
    A.character = W.pushSub.character


omit [IsAlgClosed k] in
lemma FromNil.push {A : Artin k G} (h : FromNil A)
    {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
    (f : G →* G') : FromNil (A.push f) := by
  obtain ⟨H,_,W,h⟩ := h
  let u := f.comp H.subtype
  refine ⟨u.range, Group.nilpotent_of_surjective _ u.rangeRestrict_surjective, ?_⟩
  rw [character_push_congr f h]
  obtain ⟨V,e⟩ := W.exists_pushSub u u.range le_rfl
  exact ⟨V, (W.character_push_push H.subtype f).trans e⟩

omit [DiscreteTopology G] [CharZero k] [IsAlgClosed k] in
lemma integral_of_acts (i : Irr k G) {g : G} {c : k} (h : i.rep.Acts g c) :
    IsIntegral ℤ c := by
  have := i.irred.nontrivial
  apply IsIntegral.of_pow (Nat.card_pos (α := G))
  have h' : algebraMap k (Module.End k i.rep.V) c = i.rep.ρ g := h.symm
  have : c ^ Nat.card G = 1 := by
    apply (algebraMap k (Module.End k i.rep.V)).injective
    rw [map_pow, h', ← map_pow, pow_card_eq_one', map_one, map_one]
  rw [this]
  exact isIntegral_one

variable (k) in
private lemma translate {z : G} (hz : z ∈ Subgroup.center G)
    (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → k) (A : ι → Artin k G),
      (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, FromNil (A i)) ∧
      ∀ x, ∑ i, r i * (A i).character x = W.pushSub.character (z*x) := by
  let E := H ⊔ Subgroup.center G
  obtain ⟨V,e⟩ := W.exists_pushSub H.subtype E (by rw [Subgroup.range_subtype]; exact le_sup_left)
  change W.pushSub.character = (V.push E.subtype).character at e
  let y : E := ⟨z, (show Subgroup.center G ≤ E from le_sup_right) hz⟩
  have hy : y ∈ Subgroup.center E :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Subgroup.mem_center_iff.mp hz g)
  choose c hc using fun i : Irr k E => i.irred.exists_acts_center hy
  let := Fintype.ofFinite (Irr k E)
  refine ⟨Irr k E,inferInstance,fun i => (V.mult i : k) * c i,fun i => i.rep.push E.subtype,
    fun i => (isIntegral_natCast _).mul (integral_of_acts i (hc i)),
    fun i => ⟨E,nil_sup_center H,i.rep,rfl⟩,fun x => ?_⟩
  have d := (isAdditive_character_push E.subtype).decomp V _ (Finset.subset_univ _)
  beta_reduce at d
  rw [e, d, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : (i.rep.push E.subtype).Acts z (c i) := (hc i).push _ hz
  rw [mul_assoc, Pi.smul_apply, nsmul_eq_mul, ha.mul_character]

omit [CharZero k] [IsAlgClosed k] in
private lemma induced_single (C : Subgroup G) {g : G} (hg : g ∈ C)
    {ι : Type} [Fintype ι] (A : ι → Artin k C) (r : ι → k)
    (hs : ∀ (t : G) (ht : t⁻¹*g*t ∈ C), t ∉ C →
      ∑ i, r i * (A i).character ⟨_,ht⟩ = 0) :
    ∑ i, r i * (A i).pushSub.character g = ∑ i, r i * (A i).character ⟨g,hg⟩ := by
  classical
  let := Fintype.ofFinite (G ⧸ C)
  simp_rw [pushSub, character_fromOpen, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (QuotientGroup.mk (1 : G) : G ⧸ C)]
  · let t : G ⧸ C := QuotientGroup.mk (1 : G)
    have hmt : t.out ∈ C := by simpa using QuotientGroup.eq.mp t.out_eq.symm
    have ht : t.out⁻¹*g*t.out ∈ C := C.mul_mem (C.mul_mem (C.inv_mem hmt) hg) hmt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left ht]
    let u : C := ⟨t.out⁻¹,C.inv_mem hmt⟩
    rw [show (⟨_,ht⟩ : C) = u * ⟨g,hg⟩ * u⁻¹ from Subtype.ext (by simp [u]), character_conj]
  · intro t _ hne
    split_ifs with h
    · apply hs
      intro hmt
      apply hne
      exact t.out_eq.symm.trans (Eq.symm (QuotientGroup.eq.mpr (by simpa using hmt)))
    · simp
  · simp

omit [CharZero k] [IsAlgClosed k] in
private lemma perm_zero {p : ℕ} (P : Sylow p G) (g : G)
    (hg : ∀ n : ℕ, g ^ (p ^ n) ≠ 1) :
    (triv k (P : Subgroup G)).pushSub.character g = 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ (P : Subgroup G))
  rw [pushSub, character_fromOpen]
  refine Finset.sum_eq_zero fun t _ => dite_eq_right ?_
  intro ht
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨_,ht⟩
  have h : (MulAut.conj t.out⁻¹ g) ^ (p ^ n) = 1 := by
    rw [MulAut.conj_apply, inv_inv]
    exact congrArg Subtype.val hn
  rw [← map_pow, map_eq_one_iff _ (MulAut.conj _).injective] at h
  exact hg n h


variable (k) in
lemma relation (g : G) (p : ℕ) (hp : p.Prime) :
    ∃ (c : ℕ) (ι : Type) (_ : Fintype ι) (r : ι → k) (A : ι → Artin k G),
      ¬p ∣ c ∧ (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, FromNil (A i)) ∧
      (c : k) = ∑ i, r i * (A i).character g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hs,hkill⟩ := exists_projection (G := G) p
  let n := p ^ d
  let C := Subgroup.centralizer ({g ^ n} : Set G)
  have hg : g ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl g).pow_right n)
  let x : C := ⟨g,hg⟩
  let z := x ^ n
  have hz : z ∈ Subgroup.center C :=
    Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.prop)
  have hz' := (Subgroup.center C).inv_mem hz
  have hzn : z ^ n = z := Subtype.ext (hs g)
  have test (y : C) : (z⁻¹ * y) ^ n = 1 ↔ y ^ n = z := by
    have hc : Commute z⁻¹ y := (Subgroup.mem_center_iff.mp hz' y).symm
    rw [hc.mul_pow, inv_pow, hzn, inv_mul_eq_one, eq_comm]
  let P : Sylow p C := Classical.ofNonempty
  have := P.isPGroup'.isNilpotent
  obtain ⟨ι,_,r,A,hr,hA,e⟩ := translate k hz' P (triv k _)
  refine ⟨_,ι,inferInstance,r,fun i => (A i).pushSub,
    sylow_fixed_count P ((test x).mpr rfl), hr, fun i => (hA i).push _, ?_⟩
  rw [induced_single C hg, e]
  · exact (character_perm ..).symm
  · intro t ht hnt
    rw [e]
    apply perm_zero
    intro i hi
    have hn : (z⁻¹ * (⟨_,ht⟩ : C)) ^ n = 1 :=
      Subtype.ext (hkill _ ⟨i, congrArg Subtype.val hi⟩)
    have hm : (t⁻¹*g*t)^n = g^n := congrArg Subtype.val ((test _).mp hn)
    apply hnt
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [eq_comm, ← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    rw [show t⁻¹*g*t = MulAut.conj t⁻¹ g by simp, ← map_pow, MulAut.conj_apply, inv_inv] at hm
    exact hm

end Artin.Brauer

end OAI.NumberTheory.Transcendence
