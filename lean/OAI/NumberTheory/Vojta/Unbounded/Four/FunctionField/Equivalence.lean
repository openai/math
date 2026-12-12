module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor

/-!
# Equivalence of function fields

Places, divisors, and preservation of genus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F G : Type} [Field F] [Field G] [Algebra K F] [Algebra K G]
  (e : F ≃ₐ[K] G)

def placeOfEquiv (P : Place G) : Place F where
  ord x := P.ord (e x)
  ord_zero := by simp
  ord_mul hx hy := by rw [map_mul, P.ord_mul (by simpa) (by simpa)]
  min_ord_le h := by
    rw [map_add]
    exact P.min_ord_le (by rwa [← map_add, map_ne_zero_iff _ e.injective])
  ord_algebraMap _ := by simp
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨e.symm z, by simpa⟩

def placeEquiv : Place G ≃ Place F where
  toFun := placeOfEquiv e
  invFun := placeOfEquiv e.symm
  left_inv P := Place.ext fun x => by simp [placeOfEquiv]
  right_inv P := Place.ext fun x => by simp [placeOfEquiv]

@[simp] lemma placeEquiv_ord (P : Place G) (x : F) :
    (placeEquiv e P).ord x = P.ord (e x) := rfl

lemma placeEquiv_symm : (placeEquiv e).symm = placeEquiv e.symm := rfl

@[simp] lemma placeEquiv_reg (P : Place G) (x : F) :
    (placeEquiv e P).Reg x ↔ P.Reg (e x) := .rfl

@[simp] lemma placeEquiv_van (P : Place G) (x : F) :
    (placeEquiv e P).Van x ↔ P.Van (e x) := by simp [Place.Van]

@[simp] lemma placeEquiv_res (P : Place G) (x : F) :
    (placeEquiv e P).res x = P.res (e x) := by simp [Place.res]

def divisorEquiv : Divisor F ≃+ Divisor G :=
  Finsupp.domCongr (placeEquiv e).symm

variable (D : Divisor F)

@[simp] lemma divisorEquiv_apply (P : Place G) :
    divisorEquiv e D P = D (placeEquiv e P) := rfl

@[simp] lemma deg_divisorEquiv :
    deg (divisorEquiv e D) = deg D :=
  Finsupp.sum_equivMapDomain (placeEquiv e).symm D (fun _ x => x)

@[simp] lemma mem_space_divisorEquiv (x : F) :
    e x ∈ space (divisorEquiv e D) ↔ x ∈ space D := by
  change (e x = 0 ∨ ∀ P, -D (placeEquiv e P) ≤ P.ord (e x)) ↔
    (x = 0 ∨ ∀ P, -D P ≤ P.ord x)
  rw [← (placeEquiv e).forall_congr_right]
  simp

@[simp] lemma ell_divisorEquiv :
    ell (divisorEquiv e D) = ell D := by
  refine (e.toLinearEquiv.ofSubmodules _ _ ?_).finrank_eq.symm
  rw [Submodule.map_equiv_eq_comap_symm]
  exact Submodule.ext fun y => by
    change e.symm y ∈ space D ↔ _
    rw [← mem_space_divisorEquiv e, e.apply_symm_apply]

include e in
lemma genus_eq_of_equiv : genus F = genus G := by
  have h : (⨆ D, (deg (divisorEquiv e D) + 1 - (ell (divisorEquiv e D) : ℤ)).toNat)
      = genus G :=
    (divisorEquiv e).toEquiv.iSup_comp (g := fun D => (deg D + 1 - (ell D : ℤ)).toNat)
  simpa only [genus, deg_divisorEquiv, ell_divisorEquiv] using h

end OAI.NumberTheory.Vojta.Unbounded.Four
