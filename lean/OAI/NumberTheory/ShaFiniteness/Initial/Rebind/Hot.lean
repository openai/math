module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower

/-!
# Promoting a strict local surjection to an isomorphism at equal ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Filter Function OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower
set_option synthInstance.maxSize 4096

theorem Stage.Obj.Hom.injective_of_surj_vol {C : Stage} [C.Full] {X Y : C.Obj} {f : X ⟶ₒ Y}
    (hs : Surjective f) (hv : X.vol = Y.vol) : Injective f := by
  refine ker_eq_bot.mp (eq_of_len_eq bot_le ?_).symm
  have h := len_map f ⊤
  symm
  simpa [range_eq_top.mpr hs, gap, hv] using h.symm

namespace Tower.Hom
variable {H : Stage} [H.Strict] {M : H.Motion} {T S : Tower M}

theorem iso_of_onto {L : T.Lat} {K : S.Lat} {f : T ⟶ₜ S} (hs : f.Sends L K)
    (ho : ∀ y ∈ K, ∃ x ∈ L, f x = y)
    (hr : T.rank = S.rank) : ∃ e : T ≅ₜ S, e.hom = f := by
  obtain ⟨e,h,-⟩ := Onto.iso ⟨hs,ho⟩ hr
  exact ⟨e,h⟩

end Tower.Hom
end OAI.NumberTheory.ShaFiniteness
