module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Basic

/-! # Presenting lattices by ranges of maps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

section

variable {M : Type} [AddCommGroup M] [Module (WittVector p A) M]

/-- A realization into the product. -/
abbrev Rep (p : ℕ) [Fact p.Prime] (n : ℕ) (A M : Type) [CommRing A]
    [AddCommGroup M] [Module (WittVector p A) M] :=
  M →ₛₗ[algebraMap (WittVector p A) (Ghost p A)] Vec p n A

/-- Forgetful version. -/
def restrict (f : Rep p n A M) : M →ₗ[WittVector p A] Vec p n A where
  toFun := f
  map_add' := map_add f
  map_smul' r m := by
    rw [f.map_smulₛₗ, algebraMap_smul]
    rfl

variable [ZeroCast A p] [PerfectRing A p] (r : HasRank (WittVector p A) M n)
    (f : Rep p n A M) (h : IsBC f)

include r h in
lemma injective_rep : Function.Injective f := by
  have := r.projective
  exact h.injective_projective (Ghost.witt_injective ..)

/-- Equivalence with the image. -/
def ontoRange : M ≃ₗ[WittVector p A] (restrict f).range :=
  LinearEquiv.ofInjective _ (injective_rep r f h)

/-- The lattice given by the realization. -/
def ofRep : Lat p n A where
  sub := (restrict f).range
  rank := r.equiv (ontoRange r f h)
  isBC := (IsBC.equiv (ontoRange r f h)).of_comp h

/-- Canonical identification. -/
def ofRepEquiv : M ≃ₗ[WittVector p A] (ofRep r f h).sub :=
  ontoRange r f h

@[simp] lemma ofRepEquiv_apply (x : M) : (ofRepEquiv r f h x).val = f x := rfl

lemma mem_ofRep (x : Vec p n A) :
    x ∈ (ofRep r f h).sub ↔ ∃ m : M, f m = x := Iff.rfl

end

section

variable [ZeroCast B p] [PerfectRing B p]

lemma map_le_iff (f : A →+* B) (L : Lat p n A) (N : Lat p n B) :
    L.map f ≤ N ↔ L.sub ≤ N.sub.comap (mapVec f) := spanMap_le

lemma mem_map {L : Lat p n A} (f : A →+* B) {x} (h : x ∈ L.sub) :
    mapVec f x ∈ (L.map f).sub :=
  mem_spanMap h

/-- To identify a base change it is enough to identify any semilinear
comparison exhibiting base change on underlying modules. -/
lemma map_eq (f : A →+* B) (L : Lat p n A) (N : Lat p n B)
    (g : L.sub →ₛₗ[WittVector.map (p := p) f] N.sub)
    (bc : IsBC g) (comm : ∀ x, (g x).val = mapVec f x.val) :
    L.map f = N := by
  apply le_antisymm
  · rw [map_le_iff]
    intro x hx
    have := (g ⟨x, hx⟩).property
    rw [comm] at this
    exact this
  · intro x hx
    apply bc.inductionOn (motive := fun x => x.val ∈ (L.map f).sub) ⟨x, hx⟩
    · intro x
      rw [comm]
      exact mem_map f x.property
    · exact fun _ _ => add_mem
    · exact fun s _ => Submodule.smul_mem _ s

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (WittVector p A) M] [Module (WittVector p B) N]

lemma map_eq' (f : A →+* B) (L : Lat p n A) (L' : Lat p n B)
    (e : M ≃ₗ[WittVector p A] L.sub) (e' : N ≃ₗ[WittVector p B] L'.sub)
    (g : M →ₛₗ[WittVector.map (p := p) f] N)
    (bc : IsBC g) (comm : ∀ x, (e' (g x)).val = mapVec f (e x).val) :
    L.map f = L' := by
  refine map_eq f L L' _ ((IsBC.equiv e').comp (bc.comp (IsBC.equiv e.symm))) ?_
  intro x
  change (e' (g (e.symm x))).val = _
  rw [comm, LinearEquiv.apply_symm_apply]

end
end OAI.NumberTheory.Langlands.LatticeModifications.Lat
