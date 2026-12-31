module

public import OAI.NumberTheory.Langlands.SmRep.Irred

/-!
# Identifying irreducibles by a common coefficient
-/

public section

namespace OAI.RepresentationTheory.Langlands.GK

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] {A B : SmRep G}

theorem coeff_inj (ia : A.Irred) (f : A →ₗ[ℂ] ℂ) (hf : f ≠ 0) {x y : A}
    (h : ∀ g, f (A.ρ g x) = f (A.ρ g y)) : x = y := by
  by_contra hn
  let S : A.Sub := {
    toSubmodule := {
      carrier := {v | ∀ g, f (A.ρ g v) = 0}
      add_mem' := fun hx hy g => by rw [map_add, map_add, hx, hy, add_zero]
      smul_mem' := fun _ _ hx g => by rw [map_smul, map_smul, hx, smul_zero]
      zero_mem' := fun _ => by rw [map_zero, map_zero] }
    stable := fun g _ hx k => by rw [← A.ρ_mul]; exact hx _ }
  have hm : x - y ∈ S := fun g => by rw [map_sub, map_sub, h, sub_self]
  have ht := ia.eq_top hm (sub_ne_zero.mpr hn)
  apply hf
  ext v
  have hv : v ∈ S := ht ▸ SmRep.Sub.mem_top v
  simpa only [A.ρ_one] using! hv 1

/-- Two irreducibles sharing a nonzero coefficient are isomorphic, via
an isomorphism intertwining also the chosen functionals. -/
theorem common_coeff (ia : A.Irred) (ib : B.Irred)
    (f : A →ₗ[ℂ] ℂ) (hf : f ≠ 0) (l : B →ₗ[ℂ] ℂ) (hl : l ≠ 0)
    (x : A) (hx : x ≠ 0) (y : B)
    (h : ∀ g, f (A.ρ g x) = l (B.ρ g y)) :
    ∃ e : A.Iso B, ∀ z, l (e z) = f z := by
  let S : A.Sub := {
    toSubmodule := {
      carrier := {v | ∃ w, ∀ g, l (B.ρ g w) = f (A.ρ g v)}
      zero_mem' := ⟨0, fun _ => by rw [map_zero, map_zero, map_zero, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨v,hv⟩ ⟨w,hw⟩
        exact ⟨v+w, fun _ => by simp only [map_add, hv, hw]⟩
      smul_mem' := by
        rintro c _ ⟨v,hv⟩
        exact ⟨c • v, fun _ => by simp only [map_smul, hv]⟩ }
    stable := by
      rintro g _ ⟨v,hv⟩
      exact ⟨B.ρ g v, fun _ => by rw [← B.ρ_mul, ← A.ρ_mul, hv]⟩ }
  have ht : S = ⊤ := ia.eq_top ⟨y, fun g => (h g).symm⟩ hx
  have he (v : A) : ∃ w, ∀ g, l (B.ρ g w) = f (A.ρ g v) :=
    show v ∈ S from ht ▸ SmRep.Sub.mem_top _
  choose u hu using he
  let L : A.Hom B := {
    toFun := u
    map_add' := fun _ _ => coeff_inj ib l hl fun _ => by simp only [hu, map_add]
    map_smul' := fun _ _ => coeff_inj ib l hl fun _ => by simp only [hu, map_smul, RingHom.id_apply]
    comm' := fun g v => coeff_inj ib l hl fun k => by
      change l (B.ρ k (u _)) = l (B.ρ k (B.ρ g (u v)))
      rw [hu, ← B.ρ_mul, hu, A.ρ_mul] }
  have hL (z) : l (L z) = f z := by simpa only [A.ρ_one, B.ρ_one] using! hu z 1
  have hne : L ≠ 0 := by
    intro eq
    apply hf
    ext z
    rw [← hL, eq]
    exact map_zero l
  exact ⟨L.ofBijective (ia.bijective ib hne), hL⟩

end OAI.RepresentationTheory.Langlands.GK
