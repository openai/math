module

public import OAI.NumberTheory.Langlands.SmRep.Twists
public import OAI.NumberTheory.Langlands.SmRep.InductionDefs
import OAI.NumberTheory.Langlands.SmRep.TwistBasic
import OAI.NumberTheory.Langlands.SmRep.Span

/-!
# A twist criterion

If a character is trivial on the support of a nonzero coefficient,
our irrep is isomorphic to its twist.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open SmRep

open Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : SmRep G}

def shoot (l : π →ₗ[ℂ] ℂ) : π.Hom (smoothFunctions G ℂ) where
  toFun v := ⟨fun g => l (π.ρ g v), by
    filter_upwards [π.smooth v] with a ha
    funext g
    change l (π.ρ (g*a) v) = l (π.ρ g v)
    rw [π.ρ_mul, ha]⟩
  map_add' v w := Subtype.ext (funext fun g => by
    change l (π.ρ g (v+w)) = _ + _
    rw [map_add, map_add])
  map_smul' a v := Subtype.ext (funext fun g => by
    change l (π.ρ g (a • v)) = a • _
    rw [map_smul, map_smul])
  comm' a v := Subtype.ext (funext fun g => by
    change l (π.ρ g (π.ρ a v)) = l (π.ρ (g*a) v)
    rw [π.ρ_mul])

omit [IsTopologicalGroup G] in
private lemma via_image {σ : SmRep G} (h : π.Irred) (f : π.Hom σ) (v : π) (hne : f v ≠ 0) :
    π.IsIso (σ.sub (σ.span {f v})) := by
  have hv : v ≠ 0 := fun e => hne (by rw [e, map_zero])
  have hf : f ≠ 0 := fun e => hne (by rw [e]; rfl)
  have e := map_span {v} f
  rw [h.span hv, Sub.map_top, Set.image_singleton] at e
  rw [← e]
  exact ⟨f.isoRange (h.injective hf)⟩

lemma twist_of_support [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (h : π.Irred) (χ : G →ₜ* ℂˣ) (l : π →ₗ[ℂ] ℂ) (v : π) (hne : l v ≠ 0)
    (hχ : ∀ g, l (π.ρ g v) ≠ 0 → χ g = 1) :
    (π.twist χ).IsIso π := by
  let F := shoot (π := π.twist χ) l
  have hn : shoot l v ≠ 0 := by
    intro e
    apply hne
    have h := congrFun (congrArg Subtype.val e) 1
    change l (π.ρ 1 v) = 0 at h
    rwa [π.ρ_one] at h
  have e : F v = shoot l v := by
    apply Subtype.ext
    funext g
    change l ((χ g : ℂ) • π.ρ g v) = l (π.ρ g v)
    rw [map_smul]
    by_cases hl : l (π.ρ g v) = 0
    · rw [hl, smul_zero]
    · rw [hχ g hl, Units.val_one, one_smul]
  have k := via_image (h.twist χ) F v (e ▸ hn)
  rw [e] at k
  exact k.trans (via_image h (shoot l) v hn).symm

end OAI.RepresentationTheory.Langlands.SCusp
