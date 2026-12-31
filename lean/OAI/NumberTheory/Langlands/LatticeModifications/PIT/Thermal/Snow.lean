module

public import OAI.NumberTheory.Langlands.LatticeModifications.Thermal
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Excess

/-! One-slot literal excess is directly available. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Vacuum

variable {I : Type} {M : Machine I}
variable {s : Station I} {p : Lamps M} {d : Deck s.U} {w : M.Back} {r : I → RateCard}
variable {vol : (Col → ℝ) → ℝ}

lemma Thermal.snow [SlimKit] (h : Thermal s p d w r vol)
    (ne : s.F.Nonempty) (one : ∃ t, s.F.slots = {t}) (R : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in s.U.f, ∀ A m, TestWord s.F (d.kit i) R A m →
      excess (w i) (p i).cost ((d.tray i).cell A) ≤ ε * (s.s i).unit m := by
  obtain ⟨_,_,slim⟩ := SlimKit.slim ne h.ready R
  obtain ⟨t,only⟩ := one
  filter_upwards [slim ε pos,h.scale] with i j k A m test
  rw [← k.atTest test,Scale.unit,Marker.word,test.slots,only,
    Finset.image_singleton,Finset.prod_singleton]
  have a := (j A m test t (only ▸ Finset.mem_singleton_self t)).2
  have eq : A.onSlots {t} = A := by
    rw [← only]
    exact Finset.filter_true_of_mem test.fits.1
  exact eq ▸ a

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
