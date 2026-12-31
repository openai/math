module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Ribbon

/-!
# Exact thinner palette for Y
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology


open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  {ι : Type} [Fintype ι] {cols : ι → S.clock.Color} {s : Slate S}
  {U : ι → Set S.clock.Color} {δ : ℝ}

/-- With an exact hub (e.g., from `bouquet_at` with `z = cols o`) take Y
to be **exactly** the raw palette. No blend pricing needed on Y.
Can also restrict this to any subset containing hub. -/
lemma Blend.pins (B : Blend s cols U δ) (hub : s.X (s.hub 0) = cols B.hub.1) :
    ∃ r : Ribbon s, ∃ e : ι ≃ r.G, e B.hub.1 = r.hub ∧ ∀ i, s.X (e i) = cols i := by
  classical
  let f i := (i, if i = B.hub.1 then B.hub.2 else B.unit i)
  let emit i := (B.e 0 (f i)).val
  have inj : Function.Injective emit :=
    Subtype.val_injective.comp ((B.e 0).injective.comp (fun _ _ h => congrArg Prod.fst h))
  have sends : emit B.hub.1 = (s.hub 0).val := by simp [emit, f, B.hub_eq]
  let r : Ribbon s :=
    { G := Finset.univ.image emit
      sub := Finset.image_subset_iff.mpr (fun i _ => (B.e 0 (f i)).property)
      pin := sends ▸ Finset.mem_image_of_mem emit (Finset.mem_univ B.hub.1) }
  let lift (i) : r.G := ⟨emit i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have bij : Function.Bijective lift :=
    ⟨fun _ _ h => inj (congrArg (fun x : r.G => x.val) h), fun ⟨c, hc⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨i, rfl⟩⟩
  refine ⟨r, Equiv.ofBijective lift bij, Subtype.ext sends, fun i => ?_⟩
  change s.X (emit i) = _
  by_cases hi : i = B.hub.1
  · rwa [hi, sends]
  · simp [emit, f, B.receipt, hi, B.stock]

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
