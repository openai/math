module

public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.AbelRat

/-!
# Sign masks

On a finite biproduct over a rational-linear abelian category, invariance
of a subobject under a set of diagonal signs implies invariance under every
diagonal sign whose mask is determined by those masks.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace bipro

open scoped Ac

variable {C : Ac} {S : Type*} [Finite S] (X : S → C)

def signFlip (h : S → Bool) : IsoA (bipro X) (bipro X) :=
  let u : ∀ s, Mor (X s) (X s) := fun s => if h s then -aid _ else aid _
  let e (s : S) : IsoA (X s) (X s) := by
    have hsq : u s ≫ₐ u s = aid _ := by cases v : h s <;> simp [u, v]
    exact ⟨u s, u s, hsq, hsq⟩
  bipro.iso e

theorem signFlip_hom (h : S → Bool) :
    (signFlip X h).hom = bipro.map fun s => if h s then -aid _ else aid _ :=
  rfl

@[simp] theorem signFlip_symm (h : S → Bool) : (signFlip X h).symm = signFlip X h :=
  IsoA.ext rfl

variable [Abel C]

@[simp] theorem proj_signFlip (h : S → Bool) (s : S) (x : El (bipro X)) :
    proj X s ((signFlip X h).hom x) =
      if h s then -proj X s x else proj X s x := by
  cases v : h s <;> simp [signFlip_hom, v]


theorem signFlip_xor (h k : S → Bool) :
    signFlip X (fun s => xor (h s) (k s)) =
      (signFlip X h).trans (signFlip X k) :=
  IsoA.ext (Mor.ext fun x => el_ext fun s => by
    cases e : h s <;> cases f : k s <;> simp [e,f])

variable [QLinear C] {X} {U : Sb (bipro X)}

/-- Stability under a sign implies stability under restriction to its support. -/
theorem project_sign_mem (g : S → Bool) (hinv : (signFlip X g).hom.Sends U U)
    (x : El (bipro X)) (hx : x ∈ U) (b : Bool) :
    tuple (fun s => if g s = b then proj X s x else 0) ∈ U := by
  have hx' : (signFlip X g).hom x ∈ U := hinv hx
  cases b
  · convert U.qsmul_mem (2⁻¹ : ℚ) (U.add_mem hx hx') using 1
    apply el_ext
    intro s
    cases v : g s <;> simp [v, ← two_smul ℚ]
  · convert U.qsmul_mem (2⁻¹ : ℚ) (U.sub_mem hx hx') using 1
    apply el_ext
    intro s
    cases v : g s <;> simp [v, ← two_smul ℚ]

theorem signFlip_sends (H : Set (S → Bool))
    (hinv : ∀ g ∈ H, (signFlip X g).hom.Sends U U)
    (h : S → Bool) (hd : ∀ s t, (∀ g ∈ H, g s = g t) → h s = h t) :
    (signFlip X h).hom.Sends U U := by
  suffices aux : ∀ T : Finset (S → Bool), (T : Set (S → Bool)) ⊆ H →
      ∀ D : Set S, (∀ s ∈ D, ∀ t ∈ D, (∀ g ∈ T, g s = g t) → h s = h t) →
      ∀ x ∈ U, (∀ s ∉ D, proj X s x = 0) → (signFlip X h).hom x ∈ U by
    intro x hx
    let := Fintype.ofFinite H
    refine aux H.toFinset (by simp) Set.univ ?_ x hx (by simp)
    simpa using hd
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ D hD x hx hs
    have hh : ∃ b, ∀ s ∈ D, h s = b := by
      rcases D.eq_empty_or_nonempty with hD|⟨s, hs⟩
      · exact ⟨false, by simp [hD]⟩
      · exact ⟨h s, fun t ht => hD t ht s hs (by simp)⟩
    obtain ⟨b, hb⟩ := hh
    have : (signFlip X h).hom x = if b then -x else x := el_ext fun s => by
      by_cases hsd : s ∈ D
      · cases b <;> simp [hb s hsd]
      · cases b <;> simp [hs s hsd]
    rw [this]; split
    · exact U.neg_mem hx
    · exact hx
  | @insert g T _ ih =>
    intro hT D hD x hx hs
    rw [Finset.coe_insert, Set.insert_subset_iff] at hT
    let y (b : Bool) := tuple (fun s => if g s = b then proj X s x else 0)
    have hy (b : Bool) : (signFlip X h).hom (y b) ∈ U := by
      refine ih hT.2 (D ∩ {s | g s = b}) ?_ _
        (project_sign_mem g (hinv g hT.1) x hx b) ?_
      · rintro s ⟨hs, hgs : g s = b⟩ t ⟨ht, hgt : g t = b⟩ ha
        apply hD s hs t ht
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hgs.trans hgt.symm
        exact ha _ hk
      · intro s hsd
        by_cases e : g s = b
        · have ns : s ∉ D := fun hd => hsd ⟨hd,e⟩
          simp [y, e, hs s ns]
        · simp [y, e]
    have : y false + y true = x := el_ext fun s => by cases v : g s <;> simp [y,v]
    rw [← this, Mor.map_add]
    exact U.add_mem (hy _) (hy _)

theorem prodPi_pull_of_signFlip
    (hinv : ∀ h, (signFlip X h).hom.Sends U U) :
    Sb.prodPi (fun s => (incl X s).pull U) = U := by
  classical
  refine le_antisymm (Sb.prodPi_le_iff.mpr fun _ => le_rfl) ?_
  intro x hx s
  change incl X s (proj X s x) ∈ U
  convert project_sign_mem (fun t => decide (t=s)) (hinv _) x hx true using 1
  apply el_ext
  intro t
  by_cases h : t = s
  · subst t; simp
  · simp [h, proj_incl_apply_ne X h]

end OAI.NumberTheory.Langlands.bipro
