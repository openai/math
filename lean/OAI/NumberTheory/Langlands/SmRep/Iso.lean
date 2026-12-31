module

public import OAI.NumberTheory.Langlands.SmRep.Hom

/-!
# Isomorphisms from intertwining inverse maps
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

def Hom.ofInverse (f : π.Hom σ) (g : σ.Hom π)
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) : π.Iso σ where
  toLinearEquiv := { f.toLinearMap with invFun := g, left_inv := l, right_inv := r }
  comm' := f.comm

@[simp] lemma Hom.ofInverse_apply (f : π.Hom σ) (g : σ.Hom π) (l r) (x : π) :
    f.ofInverse g l r x = f x := rfl

@[simp] lemma Hom.symm_ofInverse_apply (f : π.Hom σ) (g : σ.Hom π) (l r) (x : σ) :
    (f.ofInverse g l r).symm x = g x := rfl

def Iso.ofEq (h : π = σ) : π.Iso σ := h ▸ .refl π

lemma IsIso.of_eq (h : π = σ) : π.IsIso σ := (Iso.ofEq h).isIso

lemma isIso_iff_exists : π.IsIso σ ↔ ∃ f : π.Hom σ, Function.Bijective f :=
  ⟨fun ⟨e⟩ => ⟨e.toHom,e.bijective⟩, fun ⟨f,hf⟩ => (f.ofBijective hf).isIso⟩

@[simp] lemma Iso.zero_iff (e : π.Iso σ) (x : π) : e x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ e.injective

end OAI.NumberTheory.Langlands.SmRep
