module

public import OAI.NumberTheory.Langlands.SmRep.Constructions

/-!
# Induction

Smooth induction, unnormalized; induction with compact support
(modulo the inducing subgroup). These constructions use the right
translation convention. `f` is a continuous homomorphism, usually
a closed embedding. Use `evalInd` and `evalCind` to evaluate
vectors; `mkInd` and `mkCind` to construct them.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable (G V) in
/-- Right translation on all functions. -/
def translation : Representation ℂ G (G → V) where
  toFun g :=
    { toFun := fun v x => v (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext v x; exact congrArg v (mul_one x)
  map_mul' g g' := by ext v x; exact congrArg v (mul_assoc _ _ _).symm

variable [IsTopologicalGroup G]

variable (G V) in
@[instance_reducible]
def smoothFunctions : SmRep G := smoothPart (translation G V)

def inducingSub (π : SmRep H) (f : H →ₜ* G) : (smoothFunctions G π).Sub where
  toSubmodule :=
    { carrier := {v | ∀ h g, v.val (f h * g) = π.ρ h (v.val g)}
      zero_mem' := fun _ _ => (map_zero _).symm
      add_mem' := by
        intro a b ha hb h g
        change a.1 _ + b.1 _ = π.ρ h (_ + _)
        rw [ha h, hb h, map_add]
      smul_mem' := by
        intro c a ha h g
        change c • a.1 _ = π.ρ h (c • _)
        rw [ha h, map_smul] }
  stable x v hv h g := by
    change v.val (_ * _) = π.ρ h (v.val _)
    rw [mul_assoc, hv h]

variable (π : SmRep H) (f : H →ₜ* G)

/-- Full smooth induction. -/
def ind : SmRep G :=
  (smoothFunctions G π).sub (π.inducingSub f)

def evalInd (g : G) : π.ind f →ₗ[ℂ] π where
  toFun v := v.1.1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalInd_ρ (g x : G) (v : π.ind f) :
    π.evalInd f g ((π.ind f).ρ x v) = π.evalInd f (g * x) v := rfl

lemma evalInd_mul (h : H) (g : G) (v : π.ind f) :
    π.evalInd f (f h * g) v = π.ρ h (π.evalInd f g v) := v.property h g

lemma ext_ind {v w : π.ind f} (h : ∀ g, π.evalInd f g v = π.evalInd f g w) : v = w :=
  Subtype.ext (Subtype.ext (funext h))

lemma smooth_ind (v : π.ind f) :
    ∀ᶠ k in 𝓝 1, ∀ g : G, π.evalInd f (g * k) v = π.evalInd f g v :=
  ((π.ind f).smooth v).mono fun _ h g => congrArg (π.evalInd f g) h

def mkInd (v : G → π) (he : ∀ h g, v (f h * g) = π.ρ h (v g))
    (hs : ∀ᶠ k in 𝓝 1, ∀ g, v (g * k) = v g) : π.ind f :=
  ⟨⟨v, hs.mono fun _ h => funext h⟩, he⟩

@[simp] lemma evalInd_mkInd (v : G → π) (he hs) (g : G) :
    π.evalInd f g (π.mkInd f v he hs) = v g := rfl

def compactSub : (π.ind f).Sub where
  toSubmodule :=
    { carrier := {v | ∃ C : Set G, IsCompact C ∧
          ∀ g, π.evalInd f g v ≠ 0 → ∃ h : H, ∃ x ∈ C, g = f h * x}
      zero_mem' := ⟨∅, isCompact_empty, by simp⟩
      add_mem' := by
        rintro a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩
        refine ⟨C ∪ D, hC.union hD, fun g hg => ?_⟩
        rw [map_add] at hg
        by_cases h : π.evalInd f g a = 0
        · rw [h, zero_add] at hg
          obtain ⟨h, x, hx, e⟩ := hb _ hg
          exact ⟨h, x, Or.inr hx, e⟩
        · obtain ⟨h, x, hx, e⟩ := ha _ h
          exact ⟨h, x, Or.inl hx, e⟩
      smul_mem' := by
        rintro c a ⟨C, hC, ha⟩
        exact ⟨C, hC, fun g hg => ha g fun e => hg (by rw [map_smul, e, smul_zero])⟩ }
  stable := by
    rintro y v ⟨C, hC, hv⟩
    refine ⟨(· * y⁻¹) '' C, hC.image (by fun_prop), fun g hg => ?_⟩
    obtain ⟨h, x, hx, e⟩ := hv (g * y) hg
    exact ⟨h, _, ⟨x, hx, rfl⟩, by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩

/-- Compact induction. -/
def cind : SmRep G := (π.ind f).sub (π.compactSub f)

def cindToInd : (π.cind f).Hom (π.ind f) := (π.compactSub f).incl

def evalCind (g : G) : π.cind f →ₗ[ℂ] π := π.evalInd f g ∘ₗ (π.cindToInd f).toLinearMap

lemma evalCind_ρ (g x : G) (v : π.cind f) :
    π.evalCind f g ((π.cind f).ρ x v) = π.evalCind f (g * x) v := rfl

lemma evalCind_mul (h : H) (g : G) (v : π.cind f) :
    π.evalCind f (f h * g) v = π.ρ h (π.evalCind f g v) := v.1.property h g

lemma ext_cind {v w : π.cind f} (h : ∀ g, π.evalCind f g v = π.evalCind f g w) : v = w :=
  Subtype.ext (ext_ind π f h)

lemma smooth_cind (v : π.cind f) :
    ∀ᶠ k in 𝓝 1, ∀ g : G, π.evalCind f (g * k) v = π.evalCind f g v :=
  smooth_ind π f v.1

lemma compact_cind (v : π.cind f) :
    ∃ C : Set G, IsCompact C ∧ ∀ g, π.evalCind f g v ≠ 0 → ∃ h : H, ∃ x ∈ C, g = f h * x :=
  v.property

def mkCind (v : G → π) (he : ∀ h g, v (f h * g) = π.ρ h (v g))
    (hs : ∀ᶠ k in 𝓝 1, ∀ g, v (g * k) = v g)
    (hc : ∃ C : Set G, IsCompact C ∧ ∀ g, v g ≠ 0 → ∃ h : H, ∃ x ∈ C, g = f h * x) :
    π.cind f := ⟨π.mkInd f v he hs, hc⟩

@[simp] lemma evalCind_mkCind (v : G → π) (he hs hc) (g : G) :
    π.evalCind f g (π.mkCind f v he hs hc) = v g := rfl

end OAI.NumberTheory.Langlands.SmRep
