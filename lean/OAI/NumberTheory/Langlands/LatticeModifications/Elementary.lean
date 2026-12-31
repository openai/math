module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepsUp
public import OAI.NumberTheory.Langlands.LatticeModifications.StepBC
public import OAI.NumberTheory.Langlands.LatticeModifications.IsLattice.LatticeBC

/-!
# §2.1: compatibility with base change

Here is the compatibility statement of the proposition on elementary
modifications, for step rank `r` (`r=1` in §2.1). `spanMap f` is
base change of lattices inside the ambient module; `IsLattice.isBC`
states explicitly that on the underlying modules this realizes base
change. `QuotientPoint.map` is base change of subbundle/quotient
parameters at the leg. The last two lemmas are commutativity of the
classification squares (vertical arrows given by these base changes).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}
variable {R' B' : Type} [CommRing R'] [CommRing B']
variable {V' : Type} [AddCommGroup V'] [Module R' V']
variable {z' : R'} {π' : R' →+* B'} {L' M' : Submodule R' V'}
variable {σ : R →+* R'} {τ : B →+* B'} {f : V →ₛₗ[σ] V'}

open scoped Pointwise

lemma Leg.exists_map (H : Leg z π) (H' : Leg z' π') (ez : σ z = z') :
    ∃ τ : B →+* B', τ.comp π = π'.comp σ := by
  have h : RingHom.ker π ≤ RingHom.ker (π'.comp σ) := by
    intro x hx
    obtain ⟨y, rfl⟩ := (H.kernel x).mp hx
    simp [RingHom.mem_ker, ez, H'.zero]
  exact ⟨_, π.liftOfSurjective_comp H.surjective ⟨π'.comp σ, h⟩⟩

lemma spanMap_divide (ez : σ z = z')
    (hz : Function.Surjective (fun x : V ↦ z • x))
    (hz' : Function.Injective (fun x : V' ↦ z' • x)) (L : Submodule R V) :
    spanMap f (divide z L) = divide z' (spanMap f L) := by
  subst z'
  rw [← divide_smul hz' (spanMap f _), ← spanMap_smul, smul_divide hz]

lemma modifyUp_map (H : Leg z π) (H' : Leg z' π')
    (e : τ.comp π = π'.comp σ) (ez : σ z = z')
    (hz : Function.Surjective (fun x : V ↦ z • x))
    (hz' : Function.Injective (fun x : V' ↦ z' • x))
    (hm : ∀ x ∈ M, f x ∈ M') (hf : IsBC (f.restrict hm))
    (x : QuotientPoint B (Change π M) r) :
    modifyUp z' (x.map (hf.change e)) = spanMap f (modifyUp z x) := by
  rw [modifyUp, modifyUp, modify_map e ez hm hf H H', spanMap_divide ez hz hz']

section

variable (H : Leg z π) (H' : Leg (σ z) π')
    (e : τ.comp π = π'.comp σ) (hf : IsBC f)

include H in
lemma IsModification.spanMap (h : IsModification z π r L M)
    (H' : Leg (σ z) π') (hl : IsLattice z n L) (hf : IsBC f) :
    IsModification (σ z) π' r (spanMap f L) (spanMap f M) := by
  obtain ⟨_,e'⟩ := H.exists_map H' (σ := σ) rfl
  exact h.baseChange e' rfl (fun _ hx ↦ mem_spanMap hx) (hl.isBC hf H'.regular)

lemma downward_baseChange (hl : IsLattice z n L) (x : QuotientPoint B (Change π L) r) :
    (downward H' (hl.spanMap hf H'.regular) r
      (x.map ((hl.isBC hf H'.regular).change e))).val =
      spanMap f (downward H hl r x).val :=
  modify_map e rfl (fun _ hx ↦ mem_spanMap hx) (hl.isBC hf H'.regular) H H' x

lemma upward_baseChange (hm : IsLattice z n M) (hr : r ≤ n)
    (x : QuotientPoint B (Change π M) (n-r)) :
    (upward H' (hm.spanMap hf H'.regular) hr
      (x.map ((hm.isBC hf H'.regular).change e))).val =
      spanMap f (upward H hm hr x).val :=
  modifyUp_map H H' e rfl hm.invertible.2 (hm.spanMap hf H'.regular).invertible.1
    (fun _ hx ↦ mem_spanMap hx) (hm.isBC hf H'.regular) x

end
end OAI.NumberTheory.Langlands.LatticeModifications
