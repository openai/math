module

public import OAI.NumberTheory.Langlands.WD.Defs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Rolling

/-! # Finite tests in geometric degrees -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

variable {k : Type} [Field k] [CharZero k] (D E : WD k W)

def Covers (R : Set W) : Prop :=
  ∀ g, deg g = 0 → ∃ x ∈ R, D.r.ρ g = D.r.ρ x ∧ E.r.ρ g = E.r.ρ x

lemma finite_covers : ∃ R, Covers D E R ∧ R.Finite ∧ (∀ x ∈ R, deg x = 0) := by
  let I := {g : W | deg g = 0}
  let f := fun g => (D.r.ρ g, E.r.ρ g)
  have hI : IsCompact I := compact_ker
  have fin : (f '' I).Finite := by
    apply ((D.openKer.finite_image hI).prod (E.openKer.finite_image hI)).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨_,hg,rfl⟩,⟨_,hg,rfl⟩⟩
  choose r mem eq using fun x : f '' I => x.property
  have := fin.to_subtype
  refine ⟨Set.range r, ?_, Set.finite_range _, ?_⟩
  · intro g hg
    let x : f '' I := ⟨_, g, hg, rfl⟩
    exact ⟨r x, ⟨x,rfl⟩, congrArg Prod.fst (eq x).symm, congrArg Prod.snd (eq x).symm⟩
  · rintro _ ⟨x,rfl⟩; exact mem x

def ShortTest (Φ : W) (R : Set W) : Prop :=
  ∀ x ∈ R, ∀ m : ℤ, 1 ≤ m → m ≤ D.r.dim →
    D.r.char (x * Φ^m) = E.r.char (x * Φ^m)

lemma char_of_shortTest [IsAlgClosed k] (hd : D.r.dim = E.r.dim)
    {Φ : W} (hΦ : deg Φ = -1)
    {R : Set W} (hr : Covers D E R) (test : ShortTest D E Φ R) :
    D.r.char = E.r.char := by
  have H (x : W) (hx : deg x = 0) (m : ℤ) (h₁ : 1 ≤ m) (h₂ : m ≤ D.r.dim) :
      D.r.char (x * Φ^m) = E.r.char (x * Φ^m) := by
    obtain ⟨y, hy, hD, hE⟩ := hr x hx
    simpa only [FRep.char, map_mul, hD, hE] using test y hy m h₁ h₂
  funext g
  let m := -deg g
  let x := g / Φ^m
  rw [show g = x * Φ^m from (div_mul_cancel ..).symm]
  apply recover _ _ hd
  · simpa using H 1 (by simp)
  · exact H x (by simp [x, m, hΦ])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
