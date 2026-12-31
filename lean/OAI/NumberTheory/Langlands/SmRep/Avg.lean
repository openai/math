module

public import OAI.NumberTheory.Langlands.SmRep.AvgBasic
public import OAI.NumberTheory.Langlands.SmRep.Constructions

/-!
# Naturality and computations of compact averages
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  (π : SmRep G) {K L : Subgroup G}

lemma avg_mem_of_all (hK : IsCompact (K : Set G))
    (S : Submodule ℂ π) {x : π} (hx : ∀ k ∈ K, π.ρ k x ∈ S) :
    π.avg K x ∈ S := by
  obtain ⟨_, _, _, t, he⟩ := π.exists_sum_avg hK (Set.finite_singleton x)
  rw [he x rfl]
  exact S.smul_mem _ (S.sum_mem fun i _ => hx _ (t i).property)

variable {π} in
lemma Sub.avg_mem (S : π.Sub) (hK : IsCompact (K : Set G))
    {x : π} (hx : x ∈ S) : π.avg K x ∈ S :=
  π.avg_mem_of_all hK S.toSubmodule fun k _ => S.stable k hx

lemma avg_avg_of_le_left (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set G))
    (h : K ≤ L) (x : π) : π.avg K (π.avg L x) = π.avg L x :=
  π.avg_fixed hK (π.fixed_anti h (π.avg_mem hL x))

lemma avg_avg_of_le_right (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set G))
    (h : K ≤ L) (x : π) : π.avg L (π.avg K x) = π.avg L x :=
  π.test_avg hK (π.avg L) x fun _ hk => π.avg_ρ hL (h hk) x

lemma avg_avg (hK : IsCompact (K : Set G)) (x : π) :
    π.avg K (π.avg K x) = π.avg K x :=
  π.avg_avg_of_le_right hK hK le_rfl x

lemma map_avg (σ : SmRep H) {J : Subgroup H}
    (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set H))
    {F : Type*} [FunLike F π σ] [AddMonoidHomClass F π σ] (f : F)
    (hf : ∀ k ∈ K, ∃ j ∈ J, ∀ x, f (π.ρ k x) = σ.ρ j (f x))
    (hf' : ∀ j ∈ J, ∃ k ∈ K, ∀ x, f (π.ρ k x) = σ.ρ j (f x))
    (x : π) : f (π.avg K x) = σ.avg J (f x) := by
  have hx : f (π.avg K x) ∈ σ.fixed J := by
    intro j hj
    obtain ⟨k, hk, h⟩ := hf' j hj
    rw [← h, π.ρ_avg hK hk]
  rw [← σ.avg_fixed hJ hx]
  refine π.test_avg hK ((σ.avg J).toAddMonoidHom.comp (f : π →+ σ)) x ?_
  intro k hk
  obtain ⟨j, hj, h⟩ := hf k hk
  change σ.avg J (f _) = _
  rw [h, σ.avg_ρ hJ hj]
  rfl

variable {π} in
lemma Hom.map_avg {σ : SmRep G} (f : π.Hom σ) (hK : IsCompact (K : Set G)) (x : π) :
    f (π.avg K x) = σ.avg K (f x) :=
  π.map_avg σ hK hK f (fun k hk => ⟨k,hk,f.comm k⟩) (fun k hk => ⟨k,hk,f.comm k⟩) x

variable {π} in
lemma Iso.map_avg {σ : SmRep G} (e : π.Iso σ) (hK : IsCompact (K : Set G)) (x : π) :
    e (π.avg K x) = σ.avg K (e x) :=
  e.toHom.map_avg hK x

lemma ρ_avg_conj (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set G))
    (g : G) (h : ∀ k, g * k * g⁻¹ ∈ L ↔ k ∈ K) (x : π) :
    π.ρ g (π.avg K x) = π.avg L (π.ρ g x) := by
  refine π.map_avg π hK hL (π.ρ g) ?_ ?_ x
  · intro k hk
    exact ⟨_, (h k).mpr hk, fun x => by rw [← ρ_mul, ← ρ_mul, inv_mul_cancel_right]⟩
  · intro j hj
    refine ⟨g⁻¹ * j * g, ?_, fun x => ?_⟩
    · rwa [← h, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
    · rw [← ρ_mul, ← ρ_mul, ← mul_assoc, mul_inv_cancel_left]

lemma pull_avg (f : H →ₜ* G) {J : Subgroup H}
    (hJ : IsCompact (J : Set H)) (x : π) :
    (π.pull f).avg J x = π.avg (J.map f.toMonoidHom) x := by
  refine (π.pull f).map_avg π hJ (J := J.map f.toMonoidHom) (hJ.image (map_continuous f))
    (LinearMap.id : π →ₗ[ℂ] π) ?_ ?_ x
  · intro k hk
    exact ⟨_, ⟨k,hk,rfl⟩, fun _ => rfl⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨_, hj, fun _ => rfl⟩

lemma pairing_avg (σ : SmRep G) (hK : IsCompact (K : Set G))
    {V : Type*} [AddCommGroup V] [Module ℂ V] (B : π → σ → V)
    (hl : ∀ x y z, B (x + y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y + z) = B x y + B x z)
    (hi : ∀ k ∈ K, ∀ x y, B (π.ρ k x) (σ.ρ k y) = B x y)
    (x : π) (y : σ) :
    B (π.avg K x) y = B x (σ.avg K y) := by
  calc
    _ = B (π.avg K x) (σ.avg K y) := by
      let T := AddMonoidHom.mk' _ (hr (π.avg K x))
      symm
      refine σ.test_avg hK T y (fun k hk => ?_)
      simpa only [π.ρ_avg hK hk] using! hi k hk (π.avg K x) y
    _ = B x (σ.avg K y) := by
      let T := AddMonoidHom.mk' (fun u => B u (σ.avg K y)) (fun u v => hl u v (σ.avg K y))
      refine π.test_avg hK T x (fun k hk => ?_)
      simpa only [σ.ρ_avg hK hk] using! hi k hk x (σ.avg K y)

lemma eval_avg (hK : IsCompact (K : Set G)) (l : π.dual) (x : π) :
    π.eval (π.dual.avg K l) x = π.eval l (π.avg K x) :=
  π.dual.pairing_avg π hK (fun l x => π.eval l x) (by simp) (by simp)
    (by intros; rw [eval_ρ, ρ_inv_ρ]) l x

lemma avg_eq_of_orbit (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set G))
    (h : K ≤ L) (x : π) (hx : ∀ l ∈ L, ∃ k ∈ K, π.ρ k x = π.ρ l x) :
    π.avg K x = π.avg L x := by
  rw [← π.avg_avg_of_le_left hK hL h x]
  symm
  refine π.test_avg hL (π.avg K) x (fun l hl => ?_)
  obtain ⟨k, hk, e⟩ := hx l hl
  rw [← e, π.avg_ρ hK hk]

lemma avg_comp_of_factor {M : Subgroup G} (hK : IsCompact (K : Set G))
    (hL : IsCompact (L : Set G)) (hM : IsCompact (M : Set G))
    (h : K ≤ M) (h' : L ≤ M)
    (hf : ∀ m ∈ M, ∃ k ∈ K, ∃ l ∈ L, k * l = m)
    (x : π) : π.avg K (π.avg L x) = π.avg M x := by
  rw [π.avg_eq_of_orbit hK hM h, π.avg_avg_of_le_right hL hM h']
  intro m hm
  obtain ⟨k, hk, l, hl, rfl⟩ := hf m hm
  exact ⟨k, hk, by rw [ρ_mul, π.ρ_avg hL hl]⟩

lemma avg_eq_sum (hK : IsCompact (K : Set G)) (x : π)
    {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → K)
    (ht : ∀ k ∈ K, ∃ e : Equiv.Perm ι, ∀ i, π.ρ k (π.ρ (t i) x) = π.ρ (t (e i)) x) :
    π.avg K x = (Fintype.card ι : ℂ)⁻¹ • ∑ i, π.ρ (t i) x := by
  have hx : ∑ i, π.ρ (t i) x ∈ π.fixed K := by
    intro k hk
    obtain ⟨e, he⟩ := ht k hk
    rw [map_sum]
    exact Fintype.sum_equiv e _ _ he
  rw [← π.avg_fixed hK hx, map_sum]
  simp_rw [π.avg_ρ hK (t _).property]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]

lemma avg_finite (K : Subgroup G) [Fintype K] (x : π) :
    π.avg K x = (Fintype.card K : ℂ)⁻¹ • ∑ k : K, π.ρ k x := by
  have hK : IsCompact (K : Set G) := (Set.toFinite _).isCompact
  exact π.avg_eq_sum hK x id fun k hk => ⟨Equiv.mulLeft ⟨k,hk⟩, fun _ => (π.ρ_mul ..).symm⟩

lemma avg_eq_sum_quotient (hK : IsCompact (K : Set G)) (J : Subgroup K)
    [Fintype (K ⧸ J)] (t : K ⧸ J → K) (ht : ∀ q, (t q : K ⧸ J) = q)
    (x : π) (hx : ∀ (j : K), j ∈ J → π.ρ j x = x) :
    π.avg K x = (Fintype.card (K ⧸ J) : ℂ)⁻¹ • ∑ q, π.ρ (t q) x := by
  refine π.avg_eq_sum hK x t ?_
  rintro k hk
  let g : K := ⟨k,hk⟩
  refine ⟨MulAction.toPerm g, fun q => ?_⟩
  have eq : (↑(g * t q) : K ⧸ J) = ↑(t (g • q)) := by
    change g • (t q : K ⧸ J) = _
    rw [ht, ht]
  have h := hx _ (QuotientGroup.eq.mp eq.symm)
  rw [← ρ_mul]
  exact (π.ρ_bijective ((t (g • q) : G)⁻¹)).injective (by
    change _ = π.ρ _ (π.ρ (t (g • q)) x)
    rw [ρ_inv_ρ, ← ρ_mul]
    exact h)

end OAI.NumberTheory.Langlands.SmRep
