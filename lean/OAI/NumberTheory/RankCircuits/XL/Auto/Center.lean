module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Compact

/-!
# Centers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace GL2

variable {R : Type*} [CommRing R]

lemma mem_center (x : GL2 R) :
    x ∈ Subgroup.center (GL2 R) ↔ ∃ u, scalar u = x := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hd : x.d = x.a := by
      have e := congrArg b (h (upper 1))
      simpa [add_comm x.a] using e
    have hc : x.c = 0 := by simpa using congrArg a (h (upper 1))
    have hb : x.b = 0 := by simpa using congrArg d (h (lower 1))
    have u : IsUnit x.a := by simpa [hb,hd] using x.unit
    exact ⟨u.unit, GL2.ext rfl hb.symm hc.symm hd.symm⟩
  · rintro ⟨u,rfl⟩ y
    exact (scalar_commute ..).symm.eq

lemma scalar_mem_center (u : Rˣ) : scalar u ∈ Subgroup.center (GL2 R) :=
  (mem_center _).mpr ⟨u,rfl⟩

lemma map_mem_center {S : Type*} [CommRing S] (f : R →+* S) {x : GL2 R}
    (h : x ∈ Subgroup.center _) :
    map f x ∈ Subgroup.center _ := by
  obtain ⟨u,rfl⟩ := (mem_center x).mp h
  rw [map_scalar]
  exact scalar_mem_center _

end GL2


lemma KA.mem_center (k : KA) :
    k ∈ Subgroup.center KA ↔ ∀ q, k q ∈ Subgroup.center (Kq q) := by
  unfold KA
  rw [Subgroup.center_pi]
  simp [Subgroup.mem_pi]

lemma KA.mem_center_iff (k : KA) :
    k ∈ Subgroup.center KA ↔ ∃ u, KA.scalar u = k := by
  rw [KA.mem_center]
  simp_rw [GL2.mem_center]
  constructor
  · intro h
    choose u hu using h
    exact ⟨u, funext hu⟩
  · rintro ⟨u,rfl⟩ q
    exact ⟨_,rfl⟩

lemma GA.mem_center (g : GA) :
    g ∈ Subgroup.center GA ↔ ∀ q, evG q g ∈ Subgroup.center (Gq q) := by
  simp_rw [Subgroup.mem_center_iff]
  constructor
  · intro h q x
    simpa using congrArg (evG q) (h (hereG q x))
  · intro h x
    apply GA.ext
    intro q
    rw [map_mul, map_mul]
    exact h q _

lemma ig_mem_center (k : KA) :
    ig k ∈ Subgroup.center GA ↔ k ∈ Subgroup.center KA := by
  constructor
  · rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    intro h x
    apply ig_injective
    rw [map_mul,map_mul]
    exact h _
  · rw [GA.mem_center, KA.mem_center]
    intro h q
    exact GL2.map_mem_center _ (h q)

lemma hereG_mem_center (q : Primes) {x : Gq q} (h : x ∈ Subgroup.center _) :
    hereG q x ∈ Subgroup.center GA := by
  rw [GA.mem_center]
  intro l
  rcases eq_or_ne l q with rfl|n
  · rwa [evG_hereG]
  · rw [evG_hereG_ne n]
    exact Subgroup.one_mem _

lemma hereK_mem_center (q : Primes) {x : Kq q} (h : x ∈ Subgroup.center _) :
    hereK q x ∈ Subgroup.center GA :=
  hereG_mem_center q (GL2.map_mem_center _ h)

end OAI.NumberTheory.RankCircuits.XL.Auto
