module

public import OAI.NumberTheory.Langlands.SmRep.AvgDefs
public import OAI.NumberTheory.Langlands.SmRep.Fixed

/-!
# Existence of compact averages

We can stay entirely algebraic: each orbit is finite; given finitely many vectors,
average over the finite permutation group induced by the subgroup's action on
the union of their orbits. The finite averages glue by the usual left-invariance
vs right-invariance trick.

-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace Avg

variable {π : SmRep G} {K : Subgroup G}

def IsMix (K : Subgroup G) (f : π →ₗ[ℂ] π) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (k : ι → K),
    ∀ x, Fintype.card ι • f x = ∑ i, π.ρ (k i) x

theorem card_smul_cancel {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∀ {x y : V}, Fintype.card ι • x = Fintype.card ι • y → x = y := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℂ]
  intro x y h
  exact smul_right_injective V (r := (Fintype.card ι : ℂ))
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') h

namespace IsMix

variable {f : π →ₗ[ℂ] π}

lemma test {V : Type*} [AddCommGroup V] [Module ℂ V] (h : IsMix K f)
    {F : Type*} [FunLike F π V] [AddMonoidHomClass F π V]
    (T : F) {x : π} (hT : ∀ k ∈ K, T (π.ρ k x) = T x) :
    T (f x) = T x := by
  obtain ⟨ι, _, _, k, h⟩ := h
  apply card_smul_cancel ι
  rw [← map_nsmul, h, map_sum]
  simp [hT _ (k _).property]

lemma identity (h : IsMix K f) {x : π} (hx : x ∈ π.fixed K) :
    f x = x :=
  h.test (LinearMap.id : π →ₗ[ℂ] π) hx

end IsMix

variable (π) in
theorem exists_finite_quotient [IsTopologicalGroup G]
    (hK : IsCompact (K : Set G)) {S : Set π} (hS : S.Finite) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : K →* Q),
      Function.Surjective φ ∧
      ∀ x ∈ S, ∀ k k' : K, φ k = φ k' → π.ρ k x = π.ρ k' x := by
  let T := ⋃ x ∈ S, (fun g => π.ρ g x) '' (K : Set G)
  have : Finite T := (hS.biUnion fun x _ => π.finite_image_ρ x hK).to_subtype
  have mem x : x ∈ T ↔ ∃ y ∈ S, ∃ g ∈ K, π.ρ g y = x := by simp [T]
  have sta (k : K) (x : T) : π.ρ k x.val ∈ T := by
    obtain ⟨y, hy, g, hg, eq⟩ := (mem _).mp x.property
    exact (mem _).mpr ⟨y, hy, k * g, K.mul_mem k.property hg, by rw [ρ_mul, eq]⟩
  let φ : K →* Equiv.Perm T := {
    toFun k := {
      toFun x := ⟨_, sta k x⟩
      invFun x := ⟨_, sta k⁻¹ x⟩
      left_inv x := Subtype.ext (π.ρ_inv_ρ k x.val)
      right_inv x := Subtype.ext (π.ρ_ρ_inv k x.val)
    }
    map_one' := Equiv.ext fun x => Subtype.ext (π.ρ_one _)
    map_mul' _ _ := Equiv.ext fun x => Subtype.ext (π.ρ_mul _ _ _)
  }
  refine ⟨_, _, inferInstance, φ.rangeRestrict, φ.rangeRestrict_surjective, ?_⟩
  intro x hx k k' he
  have xt := (mem x).mpr ⟨x, hx, 1, K.one_mem, π.ρ_one _⟩
  exact congrArg (fun p => (p.val ⟨x,xt⟩).val) he

variable (π) in
lemma exists_mix [IsTopologicalGroup G]
    (hK : IsCompact (K : Set G)) {S : Set π} (hS : S.Finite) :
    ∃ f : π →ₗ[ℂ] π, IsMix K f ∧
      (∀ x ∈ S, f x ∈ π.fixed K) ∧
      (∀ x ∈ S, ∀ k ∈ K, f (π.ρ k x) = f x) := by
  obtain ⟨Q, _, _, φ, surj, act⟩ := exists_finite_quotient π hK hS
  choose t ht using surj
  let := Fintype.ofFinite Q
  let f := (Fintype.card Q : ℂ)⁻¹ • (∑ q, π.ρ (t q))
  have eq x : Fintype.card Q • f x = ∑ q, π.ρ (t q) x := by
    unfold f
    rw [LinearMap.smul_apply, LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')), one_smul]
  refine ⟨f, ⟨Q, _, inferInstance, t, eq⟩, ?_, ?_⟩
  · intro x hx k hk
    apply card_smul_cancel Q
    rw [← map_nsmul, eq, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (φ ⟨k,hk⟩)) _ _ fun q => ?_
    rw [← ρ_mul]
    exact act x hx (⟨k,hk⟩ * t q) (t (φ ⟨k,hk⟩ * q)) (by simp [ht])
  · intro x hx k hk
    apply card_smul_cancel Q
    rw [eq, eq]
    refine Fintype.sum_equiv (Equiv.mulRight (φ ⟨k,hk⟩)) _ _ fun q => ?_
    rw [← ρ_mul]
    exact act x hx (t q * ⟨k,hk⟩) (t (q * φ ⟨k,hk⟩)) (by simp [ht])

end Avg

variable (π : SmRep G) {K : Subgroup G}

open Avg

lemma exists_isAverage [IsTopologicalGroup G] (hK : IsCompact (K : Set G)) :
    ∃ e, π.IsAverage K e := by
  have h (x : π) : ∃ f : π →ₗ[ℂ] π, IsMix K f ∧ f x ∈ π.fixed K := by
    obtain ⟨f, hf, hl, -⟩ := exists_mix π hK (Set.finite_singleton x)
    exact ⟨f, hf, hl x rfl⟩
  choose f hf hl using h
  let e (x : π) := f x x
  have cmp (a : π →ₗ[ℂ] π) (ha : IsMix K a) (x : π) (hr : ∀ k ∈ K, a (π.ρ k x) = a x) :
      e x = a x := by
    calc
      e x = a (e x) := (ha.identity (hl x)).symm
      _ = _ := (hf x).test a hr
  have ap {S : Set π} (hS : S.Finite) :
      ∃ a : π →ₗ[ℂ] π, (∀ x ∈ S, e x = a x) ∧
        (∀ x ∈ S, ∀ k ∈ K, a (π.ρ k x) = a x) := by
    obtain ⟨a, ha, -, hr⟩ := exists_mix π hK hS
    exact ⟨a, fun x hx => cmp a ha x (hr x hx), hr⟩
  let E : π →ₗ[ℂ] π := {
    toFun := e
    map_add' x y := by
      obtain ⟨a, ha, -⟩ := ap (((Set.finite_singleton (x + y)).insert y).insert x)
      rw [ha x (by simp), ha y (by simp), ha (x + y) (by simp), map_add]
    map_smul' z x := by
      obtain ⟨a, ha, -⟩ := ap ((Set.finite_singleton (z • x)).insert x)
      rw [ha x (by simp), ha (z • x) (by simp), map_smul]
      rfl
  }
  refine ⟨E, fun k hk x => hl x k hk, ?_, fun x hx => (hf x).identity hx⟩
  intro k hk x
  obtain ⟨a, ha, hr⟩ := ap ((Set.finite_singleton (π.ρ k x)).insert x)
  change e (π.ρ k x) = e x
  rw [ha x (by simp), ha (π.ρ k x) (by simp)]
  exact hr x (by simp) k hk

variable [IsTopologicalGroup G]

lemma isAverage_avg (hK : IsCompact (K : Set G)) : π.IsAverage K (π.avg K) := by
  rw [avg, dite_eq_left (π.exists_isAverage hK)]
  exact (π.exists_isAverage hK).choose_spec

lemma ρ_avg (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) (x : π) :
    π.ρ k (π.avg K x) = π.avg K x :=
  (π.isAverage_avg hK).leftInvariant k hk x

lemma avg_ρ (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) (x : π) :
    π.avg K (π.ρ k x) = π.avg K x :=
  (π.isAverage_avg hK).rightInvariant k hk x

lemma avg_mem (hK : IsCompact (K : Set G)) (x : π) :
    π.avg K x ∈ π.fixed K :=
  fun _ hk => π.ρ_avg hK hk x

lemma avg_fixed (hK : IsCompact (K : Set G)) {x : π} (hx : x ∈ π.fixed K) :
    π.avg K x = x :=
  (π.isAverage_avg hK).identity x hx

lemma avg_eq_self (hK : IsCompact (K : Set G)) {x : π} :
    π.avg K x = x ↔ x ∈ π.fixed K :=
  ⟨fun h => h ▸ π.avg_mem hK x, π.avg_fixed hK⟩

lemma avg_range (hK : IsCompact (K : Set G)) :
    LinearMap.range (π.avg K) = π.fixed K := by
  ext x; constructor
  · rintro ⟨x, rfl⟩; exact π.avg_mem hK x
  · intro hx; exact ⟨x, π.avg_fixed hK hx⟩

lemma exists_mix_avg (hK : IsCompact (K : Set G)) {S : Set π} (hS : S.Finite) :
    ∃ f : π →ₗ[ℂ] π, IsMix K f ∧ ∀ x ∈ S, π.avg K x = f x := by
  obtain ⟨f, hf, hl, -⟩ := exists_mix π hK hS
  refine ⟨f, hf, fun x hx => ?_⟩
  exact (hf.test (π.avg K) (fun _ hk => π.avg_ρ hK hk x)).symm.trans
    (π.avg_fixed hK (hl x hx))

lemma test_avg {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hK : IsCompact (K : Set G))
    {F : Type*} [FunLike F π V] [AddMonoidHomClass F π V]
    (T : F) (x : π) (hT : ∀ k ∈ K, T (π.ρ k x) = T x) :
    T (π.avg K x) = T x := by
  obtain ⟨_, hf, ha⟩ := π.exists_mix_avg hK (Set.finite_singleton x)
  rw [ha x rfl]
  exact hf.test T hT

lemma exists_sum_avg (hK : IsCompact (K : Set G)) {S : Set π} (hS : S.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (k : ι → K),
      ∀ x ∈ S, π.avg K x = (Fintype.card ι : ℂ)⁻¹ • ∑ i, π.ρ (k i) x := by
  obtain ⟨f, ⟨ι, _, ne, k, hk⟩, ha⟩ := π.exists_mix_avg hK hS
  refine ⟨ι, inferInstance, ne, k, fun x hx => ?_⟩
  rw [ha x hx, ← hk, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]

lemma IsAverage.eq_avg {π : SmRep G} {f} (hf : π.IsAverage K f)
    (hK : IsCompact (K : Set G)) : f = π.avg K := by
  ext x
  exact (π.test_avg hK f x (fun k hk => hf.rightInvariant k hk x)).symm.trans
    (hf.identity _ (π.avg_mem hK _))

end OAI.NumberTheory.Langlands.SmRep
