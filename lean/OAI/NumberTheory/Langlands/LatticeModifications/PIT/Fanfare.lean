module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Paid packet criteria replay literally
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter LatticeModifications
open scoped Ac

variable {I J : Type} {M : Machine I} {v : Lamps M} (π : J → I)

abbrev Fanfare (P : Plate v) (i) (p) (c) :=
  ∃ u, (∀ a, (u a : Slip M i).Valid (word (p.term a))) ∧ c = P.packet i p u

namespace Fanfare

abbrev replay (M : Machine I) : Machine J where
  bench i := M.bench (π i)
  R i := M.R (π i)
  Mask i := M.Mask (π i)
  finite i := M.finite (π i)

abbrev copy (P : Plate v) : Plate (M := replay π M) (fun i => v (π i)) :=
  fun i => P.cut (π i)

lemma copied {P : Plate v} {j p c} :
    Fanfare P (π j) p c → Fanfare (copy π P) j p c := by
  rintro ⟨u,h,rfl⟩
  exact ⟨fun a => ⟨(u a).root,(u a).rest,(u a).fee⟩,
    fun a => ⟨(h a).principal,(h a).rest,(h a).mint⟩, rfl⟩

end Fanfare
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
