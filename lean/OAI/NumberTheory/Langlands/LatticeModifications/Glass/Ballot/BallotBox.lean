module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lantern

/-!
# Combining ballots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot

open CategoryTheory.Langlands


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

open Crystal.Singer

variable {ι : Type} [DecidableEq ι] {h : ℝ}
  {u v : (ι → ℝ) → ℝ} {p : ι → Pitch} {a b : Finset ι}

omit [LocalCore C] in
private lemma stock {X : C} {T : (ι → ℝ) → (ι → ℝ) → Sb X}
    (ok : Ballot h a u p T) (t) (w : Trips ι)
    (P : Sb X → Prop) (bot : P ⊥)
    (join : ∀ x y : Sb X, Killed h x.obj → Killed h y.obj → P x → P y → P (x ⊔ y))
    (below : ∀ i ∈ a, i ∈ w.used → P (T t (w.step i))) :
    ∃ y ≤ T t w.lo, P y ∧ drop (T t w.lo) y ≤ u t * ∏ i ∈ a, w.charge p i := by
  let f i := T t (w.step i)
  let s := a ∩ w.used
  have each (i) (hi : i ∈ s) : f i ≤ T t w.lo :=
    ok.anti t (w.le (Finset.mem_inter.mp hi).2)
  refine ⟨s.sup f, Finset.sup_le each, ?_,
    ok.cost _ _ _ (fun i ha hi => Finset.le_sup (f := f) (Finset.mem_inter.mpr ⟨ha, hi⟩))⟩
  suffices ∀ l ⊆ s, P (l.sup f) from this _ (Finset.Subset.refl _)
  intro l
  induction l using Finset.induction_on with
  | empty => simpa using bot
  | @insert i l h ih =>
    intro sub
    rw [Finset.sup_insert]
    obtain ⟨hi, sub⟩ := Finset.insert_subset_iff.mp sub
    refine join _ _ (ok.killed ..)
      (killed_cut_mono (ok.killed ..) (Finset.sup_le (fun j hj => each j (sub hj))))
      ?_ (ih sub)
    exact below i (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)] {A B D : FB C} {W : ℝ}
  {T : (ι → ℝ) → (ι → ℝ) → Sb (win W A)}
  {R : (ι → ℝ) → (ι → ℝ) → Sb (win W B)}

lemma pair (hw : 0 ≤ W) (e : IsoA (A ⊗ₒ B) D) (dj : Disjoint a b)
    (Aok : Ballot h a u p T) (Bok : Ballot h b v p R) :
    Ballot h (a ∪ b) (fun t => u t * v t) p (fun t x => enamel e h (T t x) (R t x)) where
  same ht hx := by
    rw [Aok.same (fun i hi => ht i (Finset.mem_union_left _ hi))
      (fun i hi => hx i (Finset.mem_union_left _ hi)),
      Bok.same (fun i hi => ht i (Finset.mem_union_right _ hi))
      (fun i hi => hx i (Finset.mem_union_right _ hi))]
  anti _ _ _ hx := enamel_le _ (Aok.killed ..) (Bok.killed ..) (Aok.anti _ hx) (Bok.anti _ hx)
  killed _ _ := enamel_killed _ hw (Aok.killed ..) (Bok.killed ..)
  cost t w z hz := by
    have ka := Aok.killed t w.lo
    have kb := Bok.killed t w.lo
    obtain ⟨x, ax, xz, dx⟩ := Aok.stock t w (fun x => enamel e h x (R t w.lo) ≤ z)
      (by rw [enamel_bot_left _ hw kb]; exact bot_le)
      (fun _ _ k k' hx hy => by rw [enamel_sup_left _ hw k k' kb]; exact sup_le hx hy)
      (fun i ha hi => by
        rw [← Bok.skip t w (Finset.disjoint_left.mp dj ha)]
        exact hz i (Finset.mem_union_left _ ha) hi)
    obtain ⟨y, by', yz, dy⟩ := Bok.stock t w (fun y => enamel e h (T t w.lo) y ≤ z)
      (by rw [enamel_bot_right _ hw ka]; exact bot_le)
      (fun _ _ k k' hx hy => by rw [enamel_sup_right _ hw ka k k']; exact sup_le hx hy)
      (fun i hb hi => by
        rw [← Aok.skip t w (Finset.disjoint_left.mp dj.symm hb)]
        exact hz i (Finset.mem_union_right _ hb) hi)
    rw [Finset.prod_union dj, mul_mul_mul_comm]
    exact (drop_enamel hw e ka kb ax by' xz yz).trans
      (mul_le_mul dx dy (rate_nonneg _) ((rate_nonneg _).trans dx))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Ballot
