module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.ChargePull

/-!
# Credit pullback through an entry square
-/

public section

namespace OAI.NumberTheory.Langlands.BUP

open _root_.CategoryTheory DG

variable {I : Type} {U : UFrame I}
  {C D : I → DGCat.{0}} [∀ i, Stable (C i)] [∀ i, Stable (D i)]
  {K : BUP U C} {L : BUP U D}
  {f : ∀ i, C i ⟶ D i}
  {A B : DGCat.{0}} {e : A ⟶ B}
  {a : A ⟶ K.cat} {b : B ⟶ L.cat}
  {r : ℝ} {μ : ∀ i, (D i).Obj → ℂ} {χ : B.Obj → ℂ}

theorem RecallsAt.pull_send (h : L.RecallsAt b.obj r μ χ) (k : K.Valid) (l : L.Valid)
    (m : K.Admits L id f) (w : CommSq e a b (K.send L id f)) :
    K.RecallsAt a.obj r (fun i => μ i ∘ (f i).obj) (χ ∘ e.obj) := by
  obtain ⟨ν,c,t,g⟩ := h.priced
  refine ⟨fun X => k.exists_rep _, _, c.pull (K.send L id f), fun x => ?_, fun X => ?_⟩
  · let y : L.pre.Obj := ⟨_,m.bulk _ x.2⟩
    obtain ⟨i⟩ := (m.via k l).obj x y (fun _ => ⟨.refl _⟩)
    unfold DMap.pull
    rw [c.iso i]
    exact t y
  · change _ = χ _
    rw [← g]
    change r • a.pull ((K.send L id f).pull ν) X = r • e.pull (b.pull ν) X
    rw [← c.pull_comp, ← c.pull_comp, w.w]

end OAI.NumberTheory.Langlands.BUP

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog

open DG _root_.CategoryTheory _root_.Filter

variable {I : Type} {U : UFrame I}
  {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : I → Venue L} {B : I → Venue M}
  {f : ∀ i, (A i).C ⟶ (B i).C}
  [Price.InitialAPI]

-- As Cheap.via.
theorem Cheap.canSend (h : Cheap U A B f) :
    (family U A).bup.Admits (family U B).bup id f := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  obtain ⟨_,ha⟩ := h.bound
  exact (a.inPrint.family_matches L.base_mem).admits
    (b.inPrint.family_matches M.base_mem) tendsto_id (DSeries.moves_of_toll ha)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
