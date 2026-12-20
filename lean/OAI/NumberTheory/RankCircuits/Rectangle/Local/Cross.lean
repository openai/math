module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma crate_cross (j d e : ℕ) :
    P.crate j (d+e) ⊓ (P.uu^d ◉ P.O) = P.uu^d ◉ P.crate j e := by
  have le := shift_mono (P.uu^d) (P.crate_O j e)
  have test (x : P.T) :
      (↑(P.uu^d):P.F) * P.ι x ∈ P.crate j (d+e) ↔
        (↑(P.uu^d):P.F) * P.ι x ∈ P.uu^d ◉ P.crate j e := by
    rw [cancel_shift,P.uu_pow,← map_mul,P.crate_ι,P.crate_ι]
    unfold Pane.slab; dsimp
    rw [pow_add]
    exact (P.axes.powers ..).box_cancel
  ext x
  by_cases h : x ∈ P.uu^d ◉ P.O
  · obtain ⟨_,⟨y,rfl⟩,rfl⟩ := mem_shift.mp h
    rw [Submodule.mem_inf,and_iff_left h]; exact test y
  · exact iff_of_false (fun m => h m.2) (fun m => h (le m))
end OAI.NumberTheory.RankCircuits.WPrism
