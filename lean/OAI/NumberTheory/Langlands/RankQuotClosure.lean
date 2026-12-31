module

public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.Congruence
import OAI.NumberTheory.Langlands.RawPP.Length.LengthDescend

/-!
# Existence of rank quotients

Distance zero is a congruence by nonexpansion of PP operations. Quotient and
descend the length, getting a strict rank.
-/

namespace OAI.NumberTheory.Langlands

universe u

namespace RawPP.Length.Mono

variable {C : Ac.{u}} {S : PP C} {G : Type} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {L : S.Length G} (h : L.Mono)

include h

theorem congruence : S.Congruence (fun p q => L.dist p q = 0) where
  equivalence := {
    refl := L.dist_self
    symm := fun e => (L.dist_comm ..).trans e
    trans := fun {_ q _} e e' => le_antisymm
      ((h.dist_triangle _ q _).trans (by rw [e, e', add_zero])) (h.dist_nonneg ..)
  }
  sup e e' := le_antisymm
    ((h.dist_sup ..).trans (by rw [e, e', add_zero])) (h.dist_nonneg ..)
  inf e e' := le_antisymm
    ((h.dist_inf ..).trans (by rw [e, e', add_zero])) (h.dist_nonneg ..)
  map f _ _ e := le_antisymm ((h.dist_map f ..).trans e.le) (h.dist_nonneg ..)
  pre f _ _ e := le_antisymm ((h.dist_pre f ..).trans e.le) (h.dist_nonneg ..)

theorem exists_quot' : ∃ T, Nonempty (RankQuot L T) := by
  obtain ⟨T,f,hf,ef⟩ := h.congruence.exists_quotient
  have le {X} {p q : S.pred X} (e : f p = f q) : L p ≤ L q :=
    sub_nonpos.mp (le_trans (h.sub_le_gap ..)
      ((h.gap_le_dist ..).trans ((ef _ _).mp e).le))
  obtain ⟨M,eM⟩ := L.exists_descend f hf (fun _ _ _ e => le_antisymm (le e) (le e.symm))
  have hm : M.Mono := mono_of_surjective f hf (fun _ _ _ hp => by
    rw [eM,eM]; exact h hp)
  have hs : M.Strict := by
    intro X p q lt
    obtain ⟨p,rfl⟩ := hf p
    obtain ⟨q,rfl⟩ := hf q
    apply (hm lt.le).lt_of_ne
    intro e
    apply lt.ne
    rw [ef, dist, ← eM, ← eM, f.app_sup, f.app_inf,
        sup_eq_right.mpr lt.le, inf_eq_left.mpr lt.le, e, sub_self]
  exact ⟨⟨T,M,hs⟩,⟨⟨f,fun y => hf y,fun p => eM p⟩⟩⟩

end RawPP.Length.Mono

/-- Rank quotient theorem. -/
public instance rankQuotients : RankQuotients.{u} where
  exists_quot h := h.exists_quot'

end OAI.NumberTheory.Langlands
