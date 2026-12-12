module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.NIso
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Quasi-isomorphisms after inverting a natural number
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Cx

open Function

def NAcyclic (A : Cx) (p : ℕ) : Prop := ∀ i, NNull p (A.H i)

variable {A : Cx} {B : Cx} {C : Cx} {p : ℕ}

lemma Acyclic.nAcyclic (h : A.Acyclic) : A.NAcyclic p := fun i =>
  have := h i
  NNull.of_subsingleton

namespace Hom

def NQiso (f : A ⟶ₖ B) (p : ℕ) : Prop := ∀ i, NIso p (f.H i)

variable {f : A ⟶ₖ B} {g : B ⟶ₖ C}

lemma Qiso.nQiso (h : f.Qiso) : f.NQiso p :=
  fun i => NIso.of_bijective (h i)

lemma NQiso.comp (hg : g.NQiso p) (hf : f.NQiso p) : (g.comp f).NQiso p := by
  intro i; rw [comp_H]; exact (hg i).comp (hf i)

lemma NQiso.post_iff (hg : g.NQiso p) : (g.comp f).NQiso p ↔ f.NQiso p := by
  unfold NQiso
  simp only [comp_H, (hg _).post_iff]

lemma NQiso.pre_iff (hf : f.NQiso p) : (g.comp f).NQiso p ↔ g.NQiso p := by
  unfold NQiso
  simp only [comp_H, (hf _).pre_iff]

lemma NQiso.nAcyclic_iff (h : f.NQiso p) : A.NAcyclic p ↔ B.NAcyclic p :=
  forall_congr' fun i => (h i).nNull_iff

lemma nQiso_of_null (a : A.NAcyclic p) (b : B.NAcyclic p) : f.NQiso p := by
  intro i
  refine ⟨fun x _ => a i x, fun y => ?_⟩
  obtain ⟨n, hn⟩ := b i y
  exact ⟨n, 0, by rw [map_zero, hn]⟩

end Hom

lemma fiber.nAcyclic_iff {f : A ⟶ₖ B} : (fiber f).NAcyclic p ↔ f.NQiso p := by
  constructor
  · intro h i
    constructor
    · intro x hx
      obtain ⟨y, rfl⟩ := ((les f).mid i x).mp hx
      obtain ⟨n, hn⟩ := h i y
      exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩
    · intro y
      obtain ⟨n, hn⟩ := h (i+1) (δ f rfl y)
      exact ⟨n, ((les f).right rfl _).mp (by rwa [map_nsmul])⟩
  · intro h i x
    obtain ⟨m, hm⟩ := (h i).inj ((π f).H i x) (((les f).mid i _).mpr ⟨x, rfl⟩)
    have e := sub_add_cancel i 1
    obtain ⟨y, hy⟩ := ((les f).left e (p ^ m • x)).mp (by rwa [map_nsmul])
    obtain ⟨n, hn⟩ := (h _).surj y
    exact ⟨n+m, by rw [pow_add, mul_smul, ← hy, ← map_nsmul]; exact ((les f).right e _).mpr hn⟩

lemma IsCart.nQiso_iff {D : Cx} {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
    (h : IsCart t l r b) : t.NQiso p ↔ b.NQiso p := by
  rw [← fiber.nAcyclic_iff, ← fiber.nAcyclic_iff]
  exact h.qiso.nQiso.nAcyclic_iff

end OAI.NumberTheory.Transcendence.Cx
