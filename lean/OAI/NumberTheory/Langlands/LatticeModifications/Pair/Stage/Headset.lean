module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TransmitterAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Readback

/-!
# Listening on unit wires

On a stage, convert transmission columns to pocket scalar columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac
universe u

namespace Stage

open Pocket

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
    {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : TriCat.{0}} {I : Type u} (x : Stage d r C I)
    [Abel S] [Measured S] [Abel E] [Measured E] (p : Peels d r)

lemma natural : (x.hall p).toBase.Natural := by
  intro s h a b f
  let e := (p s h).some
  change x.cast.map (peel e a).hom ≫ₐ x.cast.map ((passive d r).map f)
    = x.cast.map ((passive d r).map _) ≫ₐ x.cast.map (peel e b).hom
  rw [← AF.map_seq, ← AF.map_seq]
  exact congrArg x.cast.map (Subtype.ext ((dropAll e).natural f).symm)

variable {J : Type} [Finite J]

def innerCol {V : J → C.ac} (u : ∀ i, Mor x.seed (V i))
    (f : J → Mor (unit d r) (unit d r)) :
    Mor x.seed (bipro V) :=
  bipro.lift (fun i => x.cast.map (f i) ≫ₐ u i)

/-- Unit-wire revelation. -/
def Rings {V : J → C.ac} (u : ∀ i, Mor x.seed (V i)) (P : Price C)
    (χ : C → ℂ) (a e : ℝ) : Prop :=
  ∃ f g, Gap P (x.innerCol u f) e ∧ Gap P (x.innerCol u g) e ∧
    a ≤ ‖χ (low P (x.innerCol u f)) - χ (low P (x.innerCol u g))‖

set_option backward.isDefEq.respectTransparency.types false in
theorem rings {u : J → Sensor (x.hall p).toBase} {P : Price C}
    {χ : C → ℂ} {a e : ℝ} (h : IsCharge χ)
    (ht : Transmits u P χ a e) :
    x.Rings (fun i => (u i).arrow) P χ a e := by
  obtain ⟨s,hs,f,g,hf,hg,ha⟩ := ht
  let ι : IsoA ((passive d r) s) (unit d r) :=
    ((passive d r).iso (tRUnit s).symm).trans (peel (p s hs).some (tUnit S))
  let j := (x.hall p).toBase.cell s hs
  have hj : j.hom = x.cast.map ι.hom := by
    unfold ι
    rw [IsoA.trans_hom, AF.map_seq]
    rfl
  let z (t : J → Mor s s) (i : J) :=
    ι.inv ≫ₐ (passive d r).map (t i) ≫ₐ ι.hom
  have read (t) : readback P χ (column u hs t) =
      readback P χ (x.innerCol (fun i => (u i).arrow) (z t)) := by
    apply readback_iso P h j (IsoA.refl _)
    erw [IsoA.refl_hom, Mor.seq_aid, innerCol, bipro.seq_lift, column]
    congr 1; funext i
    change _ ≫ₐ j.hom ≫ₐ _ = j.hom ≫ₐ _ ≫ₐ _
    erw [hj, ← Mor.seq_assoc (x.cast.map ι.hom), ← x.cast.map_seq]
    simp only [z, ι.hom_inv_seq, AF.map_seq, Mor.seq_assoc]
    rfl
  refine ⟨z f,z g,?_,?_,?_⟩
  · change (readback P χ _).2.1 ≤ e ∧ (readback P χ _).2.2 ≤ e
    rwa [← read]
  · change (readback P χ _).2.1 ≤ e ∧ (readback P χ _).2.2 ≤ e
    rwa [← read]
  · change a ≤ ‖(readback P χ _).1 - (readback P χ _).1‖
    rwa [← read, ← read]

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
