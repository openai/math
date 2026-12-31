module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.BenchPhysical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Projectors
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds

/-!
# Placing a mask as fresh chart data
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {M : Type} {d : M → Model k P} {X : Type}

open Pairing Cardinal

variable {B : Stage d} {b : X → M} {s : ∀ x, Scores A (d (b x)).R}

theorem Lab.ext_read (h : B.Lab b s) {a c : B.Chart}
    (he : ∀ x, B.read (b x) a = B.read (b x) c) : a = c := by
  apply sub_eq_zero.mp
  exact h.faithful _ fun x => by rw [map_sub, he, sub_self]

/-- Start with a commuting family of projector lifts in the background.
Move them together to a fresh row as observables; projector identities
on the selected tests suffice. -/
theorem Lab.place (h : B.Lab b s)
    (i : P.I) (p : Event → Families d)
    (hbg : ∀ S, p S ∈ B.bg {i})
    (hc : ∀ S T, Commute (p S) (p T))
    (hp : ∀ x, Projectors (d (b x)) (s x) i (fun S => p S (b x)))
    (D : Set P.I) (hd : D.Countable) :
    ∃ j ∉ D, ∃ m, B.Light b s m j := by
  let := h.play
  obtain ⟨r,hr,ho⟩ := B.fresh_observables (Set.range p)
    (by rintro _ ⟨S,rfl⟩; exact hbg S)
    (by rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩; exact hc S T)
    D
    ((mk_le_aleph0_iff.mpr hd).trans_lt (aleph0_le_continuum.trans_lt P.large))
  let f S := (ho _ ⟨S,rfl⟩).chart
  have read x S : B.read (b x) (f S) = (d (b x)).move r (p S (b x)) := rfl
  have rank x S : (s x).rank (B.read (b x) (f S)) ≤ mass S := by
    rw [read, ((s x).pres_move r).rank, mul_one]
    exact (hp x).rank S
  have inf S T : f (S ⊓ T) = f S * f T := by
    refine h.ext_read fun x => ?_
    have hi : p (S ⊓ T) (b x) = _ := (hp x).inf S T
    rw [map_mul, read, read, read, hi, map_mul]
  have compl S : f Sᶜ = 1-f S := by
    refine h.ext_read fun x => ?_
    have hi : p Sᶜ (b x) = _ := (hp x).compl S
    rw [map_sub, map_one, read, read, hi, map_sub, map_one]
  have null {S} (hs : mass S = 0) : f S = 0 :=
    h.faithful _ fun x => (s x).rank_eq_zero.mp
      (((rank x S).trans_eq hs).antisymm ((s x).rank_nonneg _))
  exact ⟨_,hr,⟨f,inf,compl,null⟩,fun S => (ho _ ⟨S,rfl⟩).chart_mem,
    fun x S => ((s x).pres_move r).clear ((hp x).clear S), rank⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
