module

public import OAI.NumberTheory.Langlands.Serre.AbelBasic
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Descending lengths along the Serre quotient

Every length vanishing on the Serre class descends through the quotient. In particular every
length (in an ordered additive monoid) can be made faithful this way.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {G : Type*} [AddCommMonoid G] [PartialOrder G]

/-- The null Serre class of a length. -/
def Length.serre [IsOrderedAddMonoid G] (ℓ : Length C G) : Serre C where
  null X := ℓ X = 0
  zero := ℓ.zero
  exact := fun _ _ _ _ _ e => by
    rw [ℓ.add e, add_eq_zero_iff_of_nonneg (ℓ.nonneg _) (ℓ.nonneg _)]

namespace Serre.Quo

variable {S : Serre C} {X Y : C} (Q : S.Quo) (ℓ : Length C G)
    (h : ∀ X, S.null X → ℓ X = 0)

include h

theorem length_weak {f : Mor X Y} (w : S.Weak f) : ℓ X = ℓ Y := by
  rw [ℓ.add f.short_factor, ℓ.add f.range.short, h _ w.1, h _ w.2, zero_add, add_zero]

theorem length_iso (e : IsoA (Q.F X) (Q.F Y)) : ℓ X = ℓ Y := by
  obtain ⟨_, _, f, w, he⟩ := Q.right_roof e.hom
  have wf : S.Weak f := by
    rw [← Q.map_isIso_iff, ← he]
    exact (Q.map_isIso w).seq e.hom_isIso
  exact (length_weak ℓ h w).symm.trans (length_weak ℓ h wf)

/-- The descended length. -/
def length : Length Q.cat G where
  toFun X := ℓ (Q.repr X)
  zero := ℓ.zero
  add := by
    intro A X B f g e
    obtain ⟨U, a, b, _, _⟩ := Q.lift_short (X := Q.repr X) e
    rw [← Q.length_iso ℓ h (Y := Q.repr A) a, ← Q.length_iso ℓ h (Y := Q.repr B) b]
    exact ℓ.add U.short
  nonneg _ := ℓ.nonneg _

theorem length_apply (X : C) : Q.length ℓ h (Q.F X) = ℓ X := rfl

theorem length_sb (U : Sb X) :
    (Q.length ℓ h).sb (Q.F.sub U) = ℓ.sb U := by
  let V := Q.F.sub U
  exact Q.length_iso ℓ h (X := Q.repr V.obj)
    (V.incl_monic.iso (Q.exact.map_monic U.incl_monic) V.range_incl)

theorem length_rk (f : Mor X Y) :
    (Q.length ℓ h).rk (Q.F.map f) = ℓ.rk f := by
  unfold Length.rk
  rw [← Q.exact.sub_range, Q.length_sb]

theorem length_faithful (k : ∀ X, ℓ X = 0 → S.null X) :
    (Q.length ℓ h).Faithful :=
  fun X hx => (Q.null_iff (Q.repr X)).mp (k _ hx)

omit h

section

variable (L : Length C ℝ) (z : ∀ X, S.null X → L X = 0)

theorem length_gap (U V : Sb X) :
    (Q.length L z).sbDist (Q.F.sub U) (Q.F.sub V) = L.sbDist U V := by
  unfold Length.sbDist
  rw [← Q.exact.sub_sup, ← Q.exact.sub_inf, Q.length_sb, Q.length_sb]

theorem length_complete (hL : L.Complete) : (Q.length L z).Complete := by
  intro A a ha
  let X := Q.repr A
  change ℕ → Sb (Q.F X) at a
  obtain ⟨b, rfl⟩ : ∃ b : ℕ → Sb X, (fun i => Q.F.sub (b i)) = a :=
    ⟨fun i => (Q.sub_surj (a i)).choose, funext fun i => (Q.sub_surj (a i)).choose_spec⟩
  obtain ⟨U,hU⟩ := hL X b (by simpa only [Q.length_gap] using ha)
  exact ⟨Q.F.sub U, by simpa only [Q.length_gap]⟩

end

end Serre.Quo

end OAI.NumberTheory.Langlands
