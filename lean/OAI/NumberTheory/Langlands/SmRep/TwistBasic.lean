module

public import OAI.NumberTheory.Langlands.SmRep.Twists
public import OAI.NumberTheory.Langlands.SmRep.Irred
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Twisting by characters
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {π σ τ : SmRep G} (χ : G →ₜ* ℂˣ)

def Hom.twist (T : π.Hom σ) : (π.twist χ).Hom (σ.twist χ) :=
  ⟨T.toLinearMap, fun g x => by rw [twist_ρ,twist_ρ, map_smul, T.comm']⟩

lemma Hom.twist_apply (T : π.Hom σ) (x : π) : T.twist χ x = T x := rfl

def Hom.untwist (T : (π.twist χ).Hom (σ.twist χ)) : π.Hom σ :=
  ⟨T.toLinearMap, fun g x => by
    apply smul_right_injective _ (χ g).ne_zero
    exact (map_smul T (χ g : ℂ) (π.ρ g x)).symm.trans (T.comm g x)⟩

def twistHomEquiv (π σ : SmRep G) :
    π.Hom σ ≃ₗ[ℂ] (π.twist χ).Hom (σ.twist χ) where
  toFun := Hom.twist χ
  invFun := Hom.untwist χ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Iso.twist (e : π.Iso σ) : (π.twist χ).Iso (σ.twist χ) :=
  ⟨e.toLinearEquiv, (e.toHom.twist χ).comm⟩

lemma Iso.twist_apply (e : π.Iso σ) (x : π) : e.twist χ x = e x := rfl

lemma IsIso.twist (e : π.IsIso σ) : (π.twist χ).IsIso (σ.twist χ) :=
  (e.some.twist χ).isIso

lemma isIso_twist_iff : (π.twist χ).IsIso (σ.twist χ) ↔ π.IsIso σ :=
  ⟨fun h => ((h.some.toHom.untwist χ).ofBijective h.some.bijective).isIso, IsIso.twist χ⟩

lemma SES.twist {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) :
    SES (i.twist χ) (p.twist χ) := ⟨h.injective,h.exact,h.surjective⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
lemma mk_ext {V : Type} [AddCommGroup V] [Module ℂ V] {ρ ρ' : Representation ℂ G V} {h h'}
    (e : ∀ g x, ρ g x = ρ' g x) : mk V ρ h = mk V ρ' h' := by
  obtain rfl : ρ = ρ' := by ext; apply e
  rfl

variable (π)

lemma twist_one : π.twist 1 = π := by
  apply mk_ext
  exact fun _ _ => one_smul ℂ _

lemma twist_mul (χ' : G →ₜ* ℂˣ) : π.twist (χ * χ') = (π.twist χ').twist χ := by
  apply mk_ext
  exact fun g x => (smul_smul (χ g : ℂ) (χ' g : ℂ) (π.ρ g x)).symm

lemma twist_twist (χ' : G →ₜ* ℂˣ) : (π.twist χ).twist χ' = π.twist (χ' * χ) :=
  (twist_mul ..).symm

lemma twist_twist_inv : (π.twist χ).twist χ⁻¹ = π := by
  rw [twist_twist, inv_mul_cancel, twist_one]

lemma twist_inv_twist : (π.twist χ⁻¹).twist χ = π := by
  rw [twist_twist, mul_inv_cancel, twist_one]

lemma twist_pull [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (f : H →ₜ* G) : (π.pull f).twist (χ.comp f) = (π.twist χ).pull f := rfl

lemma twist_char (χ' : G →ₜ* ℂˣ) : (char χ').twist χ = char (χ * χ') := twist_twist ..

variable {π}

def Sub.twist (S : π.Sub) : (π.twist χ).Sub :=
  ⟨S.toSubmodule,fun g {_} hx => S.smul_mem _ (S.stable g hx)⟩

def Sub.untwist (S : (π.twist χ).Sub) : π.Sub :=
  ⟨S.toSubmodule,fun g {x} hx => by
    have h : ((χ g : ℂ)⁻¹ • (χ g : ℂ) • π.ρ g x) ∈ S.toSubmodule :=
      S.smul_mem _ (S.stable g hx)
    rwa [inv_smul_smul₀ (χ g).ne_zero] at h⟩

def twistSubEquiv (π : SmRep G) : π.Sub ≃o (π.twist χ).Sub where
  toFun := Sub.twist χ
  invFun := Sub.untwist χ
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma irred_twist_iff : (π.twist χ).Irred ↔ π.Irred :=
  (twistSubEquiv χ π).symm.isSimpleOrder_iff

lemma Irred.twist (h : π.Irred) : (π.twist χ).Irred := (irred_twist_iff χ).mpr h

end OAI.NumberTheory.Langlands.SmRep
