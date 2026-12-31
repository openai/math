module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Screen

/-!
# Home from sifted widened seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open _root_.CategoryTheory Supply PIT Stamen
open ArithmeticShtukas.Mountain

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (P : PairYears K S) {U : UFrame I} {F : Face} {m : S.Records}
  {slits : Set (Scalar (P.wide.pane U).C)}

lemma sieve {b : Beam F} {s : ℚ} (pos : b.Positive)
    (wide : ∀ i, P.wide.picks U F m (F.extend b.ray) s i →
      (P.widen U .direct F m).obj ((P.yr.plate U .direct F m).gen.obj i) ∈
        P.wide.sifted U F m slits (F.extend b.ray) s)
    {x x'} (hx : x ∈ b.home P.yr U m s)
    (e : (P.widen U .direct F m).obj x ≅ x') :
    x' ∈ P.wide.sifted U F m slits (F.extend b.ray) s := by
  obtain ⟨v, eq, ⟨j⟩⟩ := hx
  have hi : P.wide.picks U F m (F.extend b.ray) s (v, 0) := by
    change Tube (|s|+1) v.val.width (F.extend b.ray)
    rw [eq]
    refine ⟨0, le_rfl, pos.mono ?_, pos.mono ?_⟩ <;>
      linarith [neg_abs_le s, le_abs_self s]
  exact Studio.iso_mem_mullion _ _ _ _ _ _ _ (wide _ hi)
    ((P.widen U .direct F m).h.mapIso j.symm ≪≫ e)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
