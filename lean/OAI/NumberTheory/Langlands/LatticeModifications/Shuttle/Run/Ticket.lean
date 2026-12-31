module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Propagate
import OAI.NumberTheory.Langlands.Price.SRC

/-!
# Using a run after translation of the input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Probe

namespace Run

variable {ι : Type} [Fintype ι] {m : ℤ}
    {R D : DGCat.{0}} [Stable D]

def Ticket (r : Run ι m) (d : ι → ℕ) (P : Price D.triCat) (X : Diag seq D) : Prop :=
  ∀ Y : Diag seq D, (∀ s : ℕ, Nonempty (Y.ob s ≅ X.ob (r.block s))) →
    (∀ s, r.block s = r.block (s+1) → IsIso (Y.step s)) →
      r.Tax d P Y

variable {d : ι → ℕ} {r : Run ι m} {P : Price D.triCat} {X : Diag seq D}
    {j : Enh R D} {Y K : Diag seq R}

lemma Ticket.block (h : r.Ticket d P X)
    (e : ∀ n : ℕ, Nonempty ((j.comp Y).ob n ≅ X.ob n)) :
    r.Tax d P (j.comp (hop r.mono Y)) := by
  apply h _ (fun _ => e _)
  intro s eqn
  rw [DGCat.Obj.comp_step, hop_step]
  have k {i k : ℕ} (e : i = k) : IsIso (Y.go e.le) := by subst k; rw [Y.go_id]; infer_instance
  have := k eqn
  infer_instance

omit [Fintype ι] [Stable D] in
lemma block_cancel (r : Run ι m) (j : Enh R D) (Y : Diag seq R) :
    Nonempty (hop r.last_strict.monotone (j.comp (hop r.mono Y)) ≅ j.comp Y) := by
  obtain ⟨e,_⟩ := hop_comp r.last_strict.monotone j (hop r.mono Y)
  exact ⟨e ≪≫ (j.post seq).h.mapIso (hop_cancel _ _ _ r.block_last).some⟩

theorem Ticket.exit {T : DGCat.{0}} [Stable T]
    {Q : Price T.triCat} {V : Price (cat ℚ d T).triCat}
    {F : D.triCat ⥤ (cat ℚ d T).triCat}
    (h : r.Ticket d P X) (dc : P.DirectComplete)
    (sound : Sound r P Q V F) (x : P.StrongSeq X)
    (e : j.comp Y ≅ X)
    {t : Track P r.θ (j.comp (hop r.mono Y))}
    {f : K ⟶ hop r.mono Y}
    (c : Loop r P Q F t ((j.post seq).h.map f)) :
    ∃ g : hop r.last_strict.monotone K ⟶ Y, Predict P r.p ((j.post seq).h.map g) := by
  have a := c.predicts sound (h.block (fun n => ⟨asIso (atV e.hom n)⟩)) dc
    ((P.stable_strongSeq dc).via_iso ((r.block_cancel j Y).some ≪≫ e).symm x)
  obtain ⟨i⟩ := hop_cancel r.last_strict.monotone Y r.mono r.block_last
  refine ⟨hopMap _ f ≫ i.hom, (Predict.exit dc j _ a).iso dc (Iso.refl _) ((j.post seq).h.mapIso i)
    (fun n => ?_)⟩
  rw [← atV_comp, ← atV_comp, Iso.refl_hom, Category.id_comp,
      Functor.mapIso_hom, ← Functor.map_comp]

end Run
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
