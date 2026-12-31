module

public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Hinge lemma: a summand payment transfers Koszul exactness

A lattice calculation for the ordinary-year VP → XP assays in the flat fog.
The XP fee K/L embeds naturally as a retract in the VP fee F/G. To specify
the embedding we use a slightly more expensive fee (high plate U). All
plates are represented in one ambient object.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open Cube
open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}

/-- The map F/G → K/L contains a section given by U. -/
structure Hinge (K L F G U : Sb X) : Prop where
  nested : L ≤ K
  hi : F ≤ K
  lo : G ≤ L
  section_le : U ≤ F
  span : K ≤ U ⊔ L
  embed : U ⊓ L ≤ G

section
variable {K L F G U : Sb X} {K' L' F' G' U' : Sb Y}

/-- Transfer payability. -/
theorem Hinge.push
    (h : Hinge K L F G U) (h' : Hinge K' L' F' G' U')
    (f : Mor X Y)
    (lo : f.push L ≤ L') (section_hi : f.push U ≤ U') :
    f.push K ≤ K' :=
  (f.push_mono h.span).trans <| (f.push_sup ..).le.trans <| sup_le
    (section_hi.trans (h'.section_le.trans h'.hi))
    (lo.trans h'.nested)

/-- Lift a cycle to F. -/
theorem Hinge.lift
    (h : Hinge K L F G U) (h' : Hinge K' L' F' G' U')
    (f : Mor X Y)
    (lo : L ≤ f.pull L') (section_hi : U ≤ f.pull U') :
    K ⊓ f.pull L' ≤ L ⊔ F ⊓ f.pull G' := by
  calc
    _ ≤ (L ⊔ U) ⊓ f.pull L' := inf_le_inf_right _ ((sup_comm L U).symm ▸ h.span)
    _ = L ⊔ U ⊓ f.pull L' := sup_inf_assoc_of_le U lo
    _ ≤ _ := by
      refine sup_le_sup_left (le_inf (inf_le_left.trans h.section_le) ?_) L
      apply le_trans _ (f.pull_mono h'.embed)
      rw [f.pull_inf]
      exact inf_le_inf_right _ section_hi

end

variable {n : ℕ} {D : Vtx n → C}
variable {K L F G U : ∀ s, Sb (D s)}

/-- Hinges at vertices assemble layerwise. -/
theorem Hinge.layer
    (h : ∀ s, Hinge (K s) (L s) (F s) (G s) (U s)) (k : ℕ) :
    Hinge (layerCut D K k) (layerCut D L k)
      (layerCut D F k) (layerCut D G k) (layerCut D U k) where
  nested := Sb.prodPi_le_prodPi.mpr fun s => (h s).nested
  hi := Sb.prodPi_le_prodPi.mpr fun s => (h s).hi
  lo := Sb.prodPi_le_prodPi.mpr fun s => (h s).lo
  section_le := Sb.prodPi_le_prodPi.mpr fun s => (h s).section_le
  span := by
    unfold layerCut
    rw [← Sb.prodPi_sup]
    exact Sb.prodPi_le_prodPi.mpr fun s => (h s).span
  embed := by
    unfold layerCut
    rw [← Sb.prodPi_inf]
    exact Sb.prodPi_le_prodPi.mpr fun s => (h s).embed

variable (e : ∀ s t, Edge s t → Mor (D s) (D t))

/-- Edges sending a cut give a differential sending it at layer level. -/
theorem layerCut_edge
    (h : ∀ s t u, (e s t u).push (L s) ≤ L t) (k : ℕ) :
    layerCut D L k ≤ (diff D e k).pull (layerCut D L (k + 1)) := by
  rw [← Mor.sends_iff_pull, layerCut, layerCut, bipro.sends_iff_entry]
  intro t s
  rw [entry_diff, inc]
  split
  · rename_i u
    intro x hx
    have hx' := Mor.sends_iff_push.mpr (h s t u) hx
    induction sign s.val t.val using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_smul, one_smul, Mor.add_apply]; exact (L t).add_mem ih hx'
    | pred i ih =>
      rw [sub_smul, one_smul, Mor.sub_apply]; exact (L t).sub_mem ih hx'
  · intro x hx
    simp

/-- Transfer layer exactness. No square or cut commutation
beyond sending the low and section-high. -/
theorem Hinge.gap
    (h : ∀ s, Hinge (K s) (L s) (F s) (G s) (U s))
    (lo : ∀ s t u, (e s t u).push (L s) ≤ L t)
    (section_hi : ∀ s t u, (e s t u).push (U s) ≤ U t)
    (k : ℕ)
    (v : demand D e F G k ≤ supply D e F G k) :
    demand D e K L k ≤ supply D e K L k := by
  calc
    _ ≤ layerCut D L k ⊔ demand D e F G k := (layer h k).lift (layer h _) _
      (layerCut_edge e lo k) (layerCut_edge e section_hi k)
    _ ≤ layerCut D L k ⊔ supply D e F G k := sup_le_sup_left v _
    _ ≤ _ := by
      cases k with
      | zero => exact sup_le le_rfl (layer h 0).lo
      | succ k =>
        rw [supply, supply]
        exact sup_le le_sup_left
          (sup_le_sup (layer h _).lo ((diff D e k).push_mono (layer h k).hi))

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
