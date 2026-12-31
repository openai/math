module

import Mathlib.Algebra.Group.Subgroup.Ker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Family
public import OAI.NumberTheory.Langlands.EN.EmitterCore

/-! # Sensor longitudinal coordinate -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open EN

variable {G : Geo finiteKit} [EmCore G] {p ℓ m : ℕ} {T : ℝ} {q : Family G}

private theorem peel {D} {n : ℕ} (k : Killed (ℓ^(n+1)) D) :
    ∃ (A Q : ALab finiteKit) (_ : ALab.Flag A D Q), Killed ℓ A ∧ Killed (ℓ^n) Q := by
  let f : D →+ D := nsmulAddMonoidHom ℓ
  let A := ALab.ofFinite f.ker
  let Q := ALab.ofFinite f.range
  choose s hs using fun x : f.range => show ∃ y, f y = x.val from x.property
  let g : ALab.Flag A D Q :=
    { i := ⟨f.ker.subtype, trivial⟩
      p := ⟨f.rangeRestrict, trivial⟩
      σ := ⟨s, trivial⟩
      injective := fun _ _ => Subtype.ext
      exact' := by
        intro x
        constructor
        · intro h
          exact ⟨⟨x, show f x = 0 from congrArg Subtype.val h⟩, rfl⟩
        · rintro ⟨a,rfl⟩
          exact Subtype.ext a.property
      sec := fun x => Subtype.ext (hs x) }
  refine ⟨A,Q,g,fun x => Subtype.ext x.property, fun x => Subtype.ext ?_⟩
  change ℓ^n • x.val = 0
  rw [← hs x]
  simpa [pow_succ, mul_smul, f] using k (s x)

theorem FamilyOK.earnings (h : FamilyOK p ℓ m T q) {D} (k : Killed (ℓ^m) D) :
    lon (q D) = T * rate G D.lab := by
  suffices ∀ n ≤ m, ∀ D, Killed (ℓ^n) D → lon (q D) = T * rate G D.lab from this m le_rfl D k
  intro n
  induction n with
  | zero =>
    intro _ B hb
    rw [h.digit (hb.mono (by simp)), lon_anchor]
  | succ n ih =>
    intro hn B hb
    have hB := hb.mono (pow_dvd_pow ℓ hn)
    obtain ⟨A,Q,f,ha,hq⟩ := peel hb
    have hr : lon (f.quot (q B)) + lon (f.ker (q B)) = lon (q B) :=
      EmCore.lon_grade f ⟨_, (h.caps hB).capped, h.emits hB⟩
    rw [← hr, h.ker _ hB, h.quot _ hB, h.digit ha, lon_anchor,
      ih (Nat.le_of_succ_le hn) Q hq, rate_gate G f.coord, rate_prod, mul_add]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
