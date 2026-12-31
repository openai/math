module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion.InvertSingle
import OAI.NumberTheory.Langlands.NormalizeHall
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Common trimming carrier for a finite family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion

open scoped Ac


/-! Convenient versions for unital actions. -/
section

variable {C N : Ac} [Tensor N] (T : ActionA C N)
variable {W W' A A' : C} {P E Y : N}
variable (p : Mor P (Y ⊗ₒ E)) (f : Mor (T W Y) A)

theorem insert_extend (h : T.Coherent) (D : N) :
    T.map (T.insert p f) (aid D) ≫ₐ (T.assoc ..).hom =
      (T.assoc ..).hom ≫ₐ T.insert (p ▷ₐ D ≫ₐ (tAssoc ..).hom) f :=
  T.semi.insert_extend p f ⟨h.pentagon⟩ D

theorem insert_comp (u : Mor W' W) (v : Mor A A') :
    T.insert p (T.map u (aid Y) ≫ₐ f ≫ₐ v) =
      T.map u (aid P) ≫ₐ T.insert p f ≫ₐ T.map v (aid E) :=
  T.semi.insert_comp ..

theorem insert_comp_right (v : Mor A A') :
    T.insert p (f ≫ₐ v) = T.insert p f ≫ₐ T.map v (aid E) := by
  simpa only [T.map_aid, Mor.aid_seq] using insert_comp T p f (aid W) v

theorem insert_pre {D : N} (q : Mor D P) :
    T.insert (q ≫ₐ p) f = T.map (aid W) q ≫ₐ T.insert p f :=
  T.semi.insert_pre ..

theorem insert_post {D : N} (q : Mor E D) :
    T.insert (p ≫ₐ Y ◁ₐ q) f = T.insert p f ≫ₐ T.map (aid A) q :=
  T.semi.insert_post ..

end

variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)
variable {X Y Z E P : B.N} {W A : H.C} {δ : ℝ}

theorem rk_map (f : Mor W A) {D : B.N} (h : B.rank D = 1) :
    (len H.C).rk (w.T.map f (aid D)) = (len H.C).rk f := by
  have k := w.scales D
  rw [h] at k
  exact k.rk_eq _

namespace Trimmed
variable {w} {f : Mor (w.T W Y) A}

theorem pad (t : Trimmed w f δ E) (co : w.T.Coherent) {D : B.N} (h : B.rank D = 1) :
    Trimmed w f δ (E ⊗ₒ D) := by
  obtain ⟨P,p,k,l⟩ := t
  let ℓ := len H.C
  refine ⟨_, p ▷ₐ D ≫ₐ (tAssoc ..).hom, ?_, ?_⟩
  · have len_pad : ℓ (e.eval (Y ⊗ₒ E ⊗ₒ D)) = ℓ (e.eval (Y ⊗ₒ E)) := by
      simp only [ℓ, e.len_eval, B.rank_tensor, h, mul_one]
    rw [len_pad, e.eval.map_seq,
      ℓ.rk_seq_monic _ (e.eval.map_isIso (tAssoc ..).hom_isIso).monic,
      ← e.active.wr_passive, e.rk_wr, h, mul_one]
    exact k
  · rw [← ℓ.rk_epic_seq (w.T.assoc W P D).hom_epic,
        ← insert_extend w.T p f co D, ℓ.rk_seq_monic _ (w.T.assoc ..).hom_monic, rk_map w _ h]
    exact l

theorem change (t : Trimmed w f δ E) {D : B.N} (i : IsoA E D) :
    Trimmed w f δ D := by
  obtain ⟨P,p,k,l⟩ := t
  let ℓ := len H.C
  let j : IsoA (e.eval (Y ⊗ₒ E)) (e.eval (Y ⊗ₒ D)) := e.eval.iso ((tLeft Y).iso i)
  refine ⟨_, p ≫ₐ Y ◁ₐ i.hom, ?_, ?_⟩
  · have m : (e.eval.map (Y ◁ₐ i.hom)).Monic := j.hom_monic
    rwa [← ℓ.iso j, e.eval.map_seq, ℓ.rk_seq_monic _ m]
  · rw [insert_post]
    exact (ℓ.rk_seq_le_left ..).trans l

end Trimmed

/-- A common obstruction carrier. -/
theorem obstructions (r : Ready w) (hd : 0 < δ)
    {ι : Type*} [Fintype ι] {W : ι → H.C} {Y : ι → B.N}
    (f : ∀ i, Mor (w.T (W i) (Y i)) A)
    (ht : ∀ i, Thin w (f i) δ) :
    ∃ E : B.N, B.rank E = 1 ∧ ∀ i, Trimmed w (f i) (2*δ) E := by
  classical
  suffices ∀ s : Finset ι, ∃ E, B.rank E = 1 ∧ ∀ i ∈ s, Trimmed w (f i) (2*δ) E by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, B.rank_unit, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨E,h,k⟩ := ih
    obtain ⟨D,h',t⟩ := obstruction w r hd (f i) (ht i)
    refine ⟨E ⊗ₒ D, by rw [B.rank_tensor, h,h',mul_one], fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (t.pad r.coherent h).change (tBraid ..)
    · exact (k _ hj).pad r.coherent h'

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion
