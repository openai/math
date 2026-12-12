module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLCounts
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Interior modular points

Quotient description, with left action writing the **inverse** right action.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.Modularity.JL

def interiorRel : Setoid (ℍ × GLAd) where
  r x y := ∃ γ : GLQr, y.1 = GLQr.real γ • x.1 ∧ y.2 = GLQr.ad γ * x.2
  iseqv := {
    refl _ := ⟨1, by simp⟩
    symm := by rintro x y ⟨γ, h, k⟩; exact ⟨γ⁻¹, by simp [h, k]⟩
    trans := by
      rintro x y z ⟨γ, h, k⟩ ⟨δ, h', k'⟩
      exact ⟨δ * γ, by simp [h, k, h', k', mul_smul, mul_assoc]⟩ }

def Y := Quotient interiorRel

namespace Y

def mk (z : ℍ) (a : GLAd) : Y := Quotient.mk _ (z, a)

lemma mk_eq_mk {z z' : ℍ} {a a' : GLAd} :
    mk z a = mk z' a' ↔
      ∃ γ : GLQr, z' = GLQr.real γ • z ∧ a' = GLQr.ad γ * a :=
  ⟨Quotient.exact, @Quotient.sound _ interiorRel (z, a) (z', a')⟩

@[elab_as_elim] lemma inductionOn {motive : Y → Prop}
    (y : Y) (mk : ∀ z a, motive (mk z a)) : motive y :=
  Quotient.inductionOn y fun _ => mk _ _

lemma mk_surjective (y : Y) : ∃ z a, mk z a = y :=
  inductionOn y (fun _ _ => ⟨_, _, rfl⟩)

instance : SMul GLAd Y where
  smul g := Quotient.map (fun x => (x.1, x.2 * g⁻¹)) (by
    rintro x y ⟨γ, h, k⟩
    exact ⟨γ, h, by simp [k, mul_assoc]⟩)

@[simp] lemma smul_mk (g : GLAd) (z : ℍ) (a : GLAd) :
    g • mk z a = mk z (a * g⁻¹) := rfl

instance : MulAction GLAd Y where
  one_smul y := by induction y using inductionOn; simp
  mul_smul g h y := by induction y using inductionOn; simp [mul_assoc]

lemma orb_eq {z z' : ℍ} {a a' : GLAd} {K : Subgroup GLAd} :
    Orb.mk K (mk z a) = Orb.mk K (mk z' a') ↔
      ∃ γ : GLQr, z' = GLQr.real γ • z ∧ ∃ k ∈ K, a' = GLQr.ad γ * a * k := by
  rw [Orb.mk_eq_mk]
  constructor
  · rintro ⟨k, hk, eq⟩
    rw [smul_mk, mk_eq_mk] at eq
    obtain ⟨γ, h, h'⟩ := eq
    exact ⟨γ, h, k⁻¹, K.inv_mem hk, by rwa [mul_assoc]⟩
  · rintro ⟨γ, h, k, hk, h'⟩
    refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
    rw [smul_mk, mk_eq_mk]
    exact ⟨γ, h, by rwa [inv_inv, ← mul_assoc]⟩

end Y
end OAI.NumberTheory.Transcendence.Modularity.JL
