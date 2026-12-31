module

public import OAI.NumberTheory.Langlands.LatticeModifications.Down
public import OAI.NumberTheory.Langlands.FlagShape.Shape

import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Downward paths

If a path of n downward unit steps takes a rank n lattice L into zL,
the endpoint is zL. We prove over rings a useful version of the usual
length argument, with varying step sizes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {m : ℕ}

open scoped Pointwise

/-- A downward path. -/
def DownPath (z : R) (π : R →+* B) (r : Fin m → ℕ)
    (X : Fin (m+1) → Submodule R V) : Prop :=
  ∀ i : Fin m, IsModification z π (r i) (X i.castSucc) (X i.succ)

namespace DownPath

variable {z : R} {π : R →+* B} {r : Fin m → ℕ} {X : Fin (m+1) → Submodule R V}

lemma anti (h : DownPath z π r X) : Antitone X :=
  Fin.antitone_iff_succ_le.mpr (fun i => (h i).le)


variable (H : Leg z π) {P : Type} [AddCommGroup P] [Module B P]

include H

private lemma split {L M : Submodule R V} {n : ℕ}
    (h : IsModification z π n L M) (f : L →ₛₗ[π] P) :
    ∃ a : StepQuot π L M →ₗ[B] P, ∀ x, ∃ y : M,
      f x = a (stepQuot π L M x) + f ⟨y, h.le y.2⟩ := by
  have := h.hasRank.projective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id
    (stepKernel π L M).mkQ_surjective
  let g := (isBC_toChange π L).lift f
  refine ⟨g.comp s, fun x => ?_⟩
  obtain ⟨t, ht⟩ := H.surj_change (s (stepQuot π L M x))
  have hs' : stepQuot π L M t = stepQuot π L M x := by
    rw [stepQuot, LinearMap.comp_apply, ht]
    exact DFunLike.congr_fun hs _
  have hxt : (↑(x - t) : V) ∈ M :=
    (stepQuot_eq_zero H h.smul_mem _).mp (by rw [map_sub, hs', sub_self])
  refine ⟨⟨_, hxt⟩, ?_⟩
  change _ = _ + f (x - t)
  rw [LinearMap.comp_apply, ← ht, show g (toChange π L t) = f t by simp [g],
    map_sub, add_sub_cancel]


private lemma tightAux (h : DownPath z π r X) (hp : HasRank B P (∑ i, r i)) (i : Fin (m+1))
    {Q : Type} [AddCommGroup Q] [Module B Q] (hq : HasRank B Q (Fin.partialSum r i))
    (g : Q →ₗ[B] P) (f : X i →ₛₗ[π] P)
    (kill : ∀ x : X i, (x : V) ∈ X (Fin.last m) → f x = 0)
    (surj : ∀ p, ∃ q x, g q + f x = p) :
    ∀ q x, g q + f x = 0 → q = 0 ∧ (x : V) ∈ X (Fin.last m) := by
  induction i using Fin.reverseInduction generalizing Q with
  | last =>
    rw [FlagShape.sum_last] at hq
    have hinj := hq.injective_of_surjective hp (f := g) (fun p => by
      obtain ⟨q, x, h⟩ := surj p
      rw [kill x x.2, add_zero] at h
      exact ⟨q, h⟩)
    exact fun q x h => ⟨hinj (by simpa [kill x x.2] using h), x.2⟩
  | cast i ih =>
    obtain ⟨a, ha⟩ := split H (h i) f
    let s := stepQuot π (X i.castSucc) (X i.succ)
    let f' := f.comp (Submodule.inclusion (h i).le)
    have sub (p q x) (h : g q + f x = p) :
        ∃ y, g.coprod a (q, s x) + f' y = p := by
      obtain ⟨y, hy⟩ := ha x
      exact ⟨y, by rw [← h, hy, ← add_assoc]; rfl⟩

    specialize ih (by rw [Fin.partialSum_succ]; exact hq.prod (h i).hasRank) (g.coprod a) f'
      (fun x hx => kill _ hx)
      (fun p => by obtain ⟨q, x, hx⟩ := surj p; exact ⟨_, sub p q x hx⟩)
    intro q x hx
    obtain ⟨y, hy⟩ := sub 0 q x hx
    have hp := (ih _ _ hy).1
    have hh : s x = 0 := congrArg Prod.snd hp
    have xm := (stepQuot_eq_zero H (h i).smul_mem x).mp hh
    refine ⟨congrArg Prod.fst hp, (ih (q, 0) ⟨x, xm⟩ ?_).2⟩
    change g q + a 0 + f x = 0
    simpa


lemma tight (h : DownPath z π r X) (hp : HasRank B P (∑ i, r i))
    (f : X 0 →ₛₗ[π] P)
    (kill : ∀ x : X 0, (x : V) ∈ X (Fin.last m) → f x = 0)
    (surj : Function.Surjective f) (x : X 0) (hx : f x = 0) :
    (x : V) ∈ X (Fin.last m) := by
  have hq : HasRank B (Empty → B) (Fin.partialSum r 0) := by simpa using HasRank.pi B Empty
  exact (tightAux H h hp 0 hq 0 f kill
    (fun p => by obtain ⟨y, rfl⟩ := surj p; exact ⟨0, y, by simp⟩)
    0 x (by simp [hx])).2

lemma returns (h : DownPath z π r X) (hr : HasRank R (X 0) (∑ i, r i))
    (he : X (Fin.last m) ≤ z • X 0) :
    X (Fin.last m) = z • X 0 := by
  apply le_antisymm he
  rintro _ ⟨x, hx, rfl⟩
  refine tight H h (hr.baseChange (isBC_toChange π _)) _ ?_ H.surj_change
    (z • (⟨x, hx⟩ : X 0)) (by rw [map_smulₛₗ, H.zero, zero_smul])
  intro y hy
  obtain ⟨t, ht, ht'⟩ := he hy
  exact (H.change_eq_zero y).mpr ⟨⟨t, ht⟩, Subtype.ext ht'⟩

end DownPath
end OAI.NumberTheory.Langlands.LatticeModifications
