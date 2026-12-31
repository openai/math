module

public import OAI.NumberTheory.Langlands.Reel.ChorusHub
import OAI.NumberTheory.Langlands.Reel.Chorus.Centered
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis
import OAI.NumberTheory.Langlands.FRep.Extension

/-!
# Stage construction
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Chorus
open _root_.Filter Module

lemma fixed {k G : Type} [Field k] [Group G] {X : FRep k G}
    (s : X.Simple) (ne : ¬ X.Iso 1) (x : X) (h : ∀ g, X.ρ g x = x) : x = 0 := by
  obtain ⟨f,e⟩ := X.homOne.surjective ⟨x,h⟩
  obtain rfl : f = 0 := by
    by_contra hf
    exact ne (FRep.simple_one.iso s hf).symm
  rw [map_zero] at e
  exact congrArg Subtype.val e.symm

variable [PeriodRings] [GeoAPI] {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {X : FRep (QpBar ℓ) (AbsGal F)}
    (w : Water ι) (c : Fin m → X.Z1) (h : X.Geometric)
    (ex : ∀ i, (c i).extension.Geometric) (i : LinearIndependent (QpBar ℓ) (X.mkH1 ∘ c))

include h
omit [GeoAPI] in
private lemma stable (dim : X.dim = n) :
    ∃ x : Basis (Fin n) (QpBar ℓ) X, ∀ g, UnitBox (LinearMap.toMatrix x x (X.ρ g)) := by
  subst n
  exact h.isContinuous.exists_stable_basis (finBasis _ X)

include ex i

theorem sw (dim : X.dim = n) (s : X.Simple) (ne : ¬ X.Iso 1) :
    ∀ᶠ u in w.flow, ∃ a : Stage (integers u.1.K) (AbsGal F) n m,
      a.Meets u.2 X ∧ Stage.Detect a.O := by
  obtain ⟨x,b⟩ := stable h dim
  obtain ⟨y,d,box⟩ := stage_detect c x h.isContinuous i (fixed s ne) b
  filter_upwards [hub w c h ex x y box] with u hu
  obtain ⟨a,z,g⟩ := hu
  exact ⟨a,g,z.detect u.2.int_injective d⟩

omit ex i

lemma center (g) (det : LinearMap.det (1 - X.ρ g) ≠ 0)
    (c : X.Z1) (t : c.extension.Geometric) :
    ∃ d : X.Z1, X.mkH1 d = X.mkH1 c ∧ d.extension.Geometric ∧ d g = 0 := by
  obtain ⟨x,e⟩ : ∃ x, (1 - X.ρ g) x = c g :=
    (LinearMap.equivOfDetNeZero _ det).surjective _
  let d := c + FRep.coboundary h.isContinuous x
  have hd : X.mkH1 d = X.mkH1 c := by simp [d]
  obtain ⟨f,_⟩ := (d.represents_iff_mkH1_eq c).mpr hd
  refine ⟨d,hd,(show d.extension.Iso c.extension from ⟨f⟩).geometric_iff.mpr t,?_⟩
  change c g + (X.ρ g x - x) = 0
  rw [← e,LinearMap.sub_apply,End.one_apply]
  abel


include ex i

theorem sr (dim : X.dim = n) (g) (det : LinearMap.det (1 - X.ρ g) ≠ 0) :
    ∀ᶠ u in w.flow, ∃ a : Stage (integers u.1.K) (AbsGal F) n m,
      a.Meets u.2 X ∧ a.Centered g ∧
        ∃ (d : Fin m → X.Z1)
          (x : Basis (Fin n) (QpBar ℓ) X) (z : Basis (Fin m) (QpBar ℓ) (Z m (QpBar ℓ))),
          (∀ j, X.mkH1 (d j) = X.mkH1 (c j)) ∧
            Stage.Maps u.2.int a (stage d x (x.prod (x.prod z))) := by
  choose d e t zero using fun j => center h g det (c j) (ex j)
  have li : LinearIndependent (QpBar ℓ) (X.mkH1 ∘ d) := by
    rwa [show X.mkH1 ∘ d = X.mkH1 ∘ c from funext e]
  obtain ⟨x,b⟩ := stable h dim
  rw [← LinearMap.det_toMatrix x, map_sub, LinearMap.toMatrix_one] at det
  obtain ⟨y,r,box⟩ := stage_centered d x li b g det zero
  filter_upwards [hub w d h t x (full x y) box] with u hu
  obtain ⟨a,z,g⟩ := hu
  exact ⟨a,g,z.centered u.2.int_injective r,d,x,y,e,z⟩

end OAI.NumberTheory.Langlands.Reel.Chorus
