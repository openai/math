module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import OAI.NumberTheory.Langlands.LatticeModifications.Columns.ColumnsStep

/-!
# Cosets as submodules; steps as modifications
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Function

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]

namespace Coset

/-- Lattice submodule in each factor. -/
def sub : Coset n E A R → E → Submodule A (Fin n → R) :=
  lift (fun g e => Columns.span A (g e)) (fun _ _ => funext fun _ => Columns.span_mul_map ..)

@[simp]
lemma sub_mk (g : Gauge n E R) (e : E) :
    (mk A g).sub e = Columns.span A (g e) := rfl

lemma sub_injective (h : Injective (algebraMap A R)) :
    Injective (sub (n := n) (E := E) (A := A) (R := R)) := by
  intro L M hLM
  cases L with | mk g =>
  cases M with | mk g' =>
  choose a ha using fun e => (Columns.span_eq_iff h).mp
    (show Columns.span A (g e) = Columns.span A (g' e) from congrFun hLM e)
  exact mk_eq_mk.mpr ⟨a,funext ha⟩

lemma isBC (h : Injective (algebraMap A R)) (L : Coset n E A R) (e : E) :
    IsBC (Columns.inc (L.sub e)) := by
  cases L
  exact Columns.isBC h _

lemma rank (h : Injective (algebraMap A R)) (L : Coset n E A R) (e : E) :
    HasRank A (L.sub e) n := by
  cases L
  rename_i g
  rw [sub_mk]
  simpa using Columns.rank h (g e)
lemma exists_sub [IsLocalRing A] (L : E → Submodule A (Fin n → R))
    (h : ∀ e, IsBC (Columns.inc (L e))) (hR : ∀ e, HasRank A (L e) n) :
    ∃ c, sub c = L := by
  choose g hg using fun e => Columns.exists_span (h e) (by simpa using hR e)
  exact ⟨mk A g, funext hg⟩

lemma sub_smul (g : Gauge n E R) (L : Coset n E A R) (e : E) :
    (g • L).sub e = (L.sub e).map
      ((Columns.lin (g e)).restrictScalars A).toLinearMap := by
  cases L
  exact Columns.span_mul ..

lemma sub_shiftMap {E' B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : E ≃ E') (f : A →+* B) (g : R →+* S)
    (h : ∀ a, g (algebraMap A R a) = algebraMap B S (f a))
    (u : (Fin n → R) →ₛₗ[f] (Fin n → S)) (hu : ∀ x i, u x i = g (x i))
    (L : Coset n E A R) (e : E') :
    (shiftMap s f g h L).sub e = spanMap u (L.sub (s.symm e)) := by
  cases L
  rw [shiftMap_mk, sub_mk, sub_mk]
  exact (Columns.spanMap_span _ (fun _ => funext (hu _))).symm

end Coset

namespace Step

variable {s : Step n E} {t : Rˣ} {L M : Coset n E A R}

lemma Modifies.rev (h : s.Modifies t L M) : s.rev.Modifies t M L := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨_,rfl, by rw [diag_rev, mul_inv_cancel_right]⟩
lemma rev_modifies_iff : s.rev.Modifies t M L ↔ s.Modifies t L M :=
  ⟨fun h => rev_rev s ▸ h.rev, Modifies.rev⟩

lemma diag_off (t : Rˣ) {e : E} (he : e ≠ s.factor) : s.diag t e = 1 := by
  classical
  apply Units.ext
  change Gauge.matrix _ _ = 1
  rw [matrix_diag]
  simp [he]

lemma Modifies.off (h : s.Modifies t L M) {e : E} (he : e ≠ s.factor) :
    L.sub e = M.sub e := by
  obtain ⟨x,rfl,rfl⟩ := h
  rw [Coset.sub_mk,Coset.sub_mk,Pi.mul_apply,diag_off _ he,mul_one]

lemma modifies_sub_iff (inj : Injective (algebraMap A R)) :
    s.Modifies t L M ↔
      (∃ g, Columns.span A g = L.sub s.factor ∧
        Columns.span A (g * s.diag t s.factor) = M.sub s.factor) ∧
      (∀ e ≠ s.factor, L.sub e = M.sub e) := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun _ => h.off⟩
    obtain ⟨x,rfl,rfl⟩ := h
    exact ⟨x s.factor,rfl,rfl⟩
  · rintro ⟨⟨g,hg,hg'⟩,hoff⟩
    cases L with | mk x =>
    refine ⟨update x s.factor g, Coset.sub_injective inj (funext ?_),
      Coset.sub_injective inj (funext ?_)⟩
    · intro e
      rw [Coset.sub_mk]
      by_cases he : e = s.factor
      · rw [he,update_self,hg]
      · rw [update_of_ne he,Coset.sub_mk]
    · intro e
      rw [Coset.sub_mk, Pi.mul_apply]
      by_cases he : e = s.factor
      · rw [he,update_self,hg']
      · rw [update_of_ne he, diag_off _ he, mul_one, ← hoff e he, Coset.sub_mk]

variable {B : Type} [CommRing B] {z : A} {π : A →+* B}

lemma card_first (s : Step n E) :
    Nat.card {i : Fin n // i.val < s.rank} = s.rank := by
  let e : {i : Fin n // i.val < s.rank} ≃ Fin s.rank :=
    ⟨fun i => ⟨i.1.1,i.2⟩, fun i => ⟨⟨i.1,i.2.trans_le s.rank_le⟩,i.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_fin]

lemma diag_factor (hs : s.down = true) (t : Rˣ) :
    (s.diag t s.factor).val = Matrix.diagonal
      (fun i => if i.val < s.rank then t.val else (1 : R)) := by
  classical
  change Gauge.matrix _ _ = _
  rw [matrix_diag]
  simp [hs]

lemma Modifies.down (h : s.Modifies t L M) (inj : Injective (algebraMap A R))
    (H : Leg z π) (ht : t.val = algebraMap A R z) (hs : s.down = true) :
    IsModification z π s.rank (L.sub s.factor) (M.sub s.factor) := by
  obtain ⟨g,e,e'⟩ := ((modifies_sub_iff inj).mp h).1
  rw [← e, ← e', ← s.card_first]
  exact Columns.diag_modification inj H g _ _ (by rw [diag_factor hs, ht])
lemma modifies_down_iff [IsLocalRing A] (inj : Injective (algebraMap A R))
    (H : Leg z π) (ht : t.val = algebraMap A R z) (hs : s.down = true) :
    s.Modifies t L M ↔
      IsModification z π s.rank (L.sub s.factor) (M.sub s.factor) ∧
      ∀ e ≠ s.factor, L.sub e = M.sub e := by
  rw [modifies_sub_iff inj, ← s.card_first]
  refine and_congr_left fun _ => (Columns.modification_iff inj H (L.isBC inj _)
    (by simpa using L.rank inj s.factor) _ _ ?_).symm
  rw [diag_factor hs, ht]

lemma modifies_iff [IsLocalRing A] (inj : Injective (algebraMap A R))
    (H : Leg z π) (ht : t.val = algebraMap A R z) :
    s.Modifies t L M ↔
      (if s.down then IsModification z π s.rank (L.sub s.factor) (M.sub s.factor)
       else IsModification z π s.rank (M.sub s.factor) (L.sub s.factor)) ∧
      ∀ e ≠ s.factor, L.sub e = M.sub e := by
  split
  · exact modifies_down_iff inj H ht ‹_›
  · rename_i hs
    rw [← rev_modifies_iff, modifies_down_iff inj H ht (by simp [hs])]
    exact and_congr_right (fun _ => forall₂_congr (fun _ _ => eq_comm))

end Step
end OAI.NumberTheory.Langlands.LatticeModifications
