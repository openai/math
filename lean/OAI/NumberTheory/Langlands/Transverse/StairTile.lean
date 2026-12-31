module

public import OAI.NumberTheory.Langlands.Transverse.Stair
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Finite staircase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {X Y B W V U : C}

omit [Tensor C] in
private lemma matrix_fill (ι : Type) [Finite ι] (Z : ι → C) (F G : AF C C)
    (h : ∀ i j, Mor (F (Z i)) (G (Z j))) :
    ∃ f : Mor (F (bipro Z)) (G (bipro Z)), ∀ i j,
      F.map (bipro.incl Z i) ≫ₐ f ≫ₐ G.map (bipro.proj Z j) = h i j := by
  refine ⟨(F.biproIso Z).hom ≫ₐ bipro.matrix (fun j i => h i j) ≫ₐ (G.biproIso Z).inv,
    fun i j => ?_⟩
  rw [Mor.seq_assoc, AF.incl_biproIso_hom_seq, Mor.seq_assoc, AF.biproIso_inv_proj]
  exact bipro.entry_matrix ..

private def slot (e : IsoA (V ⊗ₒ B) U) (X : C) :
    IsoA ((X ⊗ₒ V) ⊗ₒ B) (X ⊗ₒ U) :=
  (tAssoc X V B).trans ((tLeft X).iso e)

private def tile (e : IsoA (V ⊗ₒ B) U) (f : Mor (X ⊗ₒ V) (Y ⊗ₒ V)) :
    Mor (X ⊗ₒ U) (Y ⊗ₒ U) :=
  (slot e X).inv ≫ₐ f ▷ₐ B ≫ₐ (slot e Y).hom

private lemma via_tile (e : IsoA (V ⊗ₒ B) U)
    {g : Mor (X ⊗ₒ W) (Y ⊗ₒ W)} {f : Mor (X ⊗ₒ V) (Y ⊗ₒ V)} {n : ℕ}
    (s : Fin n → Mor U W) (t : Fin n → Mor W U)
    (diag : ∀ i, X ◁ₐ s i ≫ₐ g ≫ₐ Y ◁ₐ t i = tile e f)
    (off : ∀ i j, i < j → X ◁ₐ s i ≫ₐ g ≫ₐ Y ◁ₐ t j = 0) :
    Steps g f n B := by
  have aux (i j : Fin n) :
      (tAssoc X V B).hom ≫ₐ X ◁ₐ (e.hom ≫ₐ s i) ≫ₐ g ≫ₐ Y ◁ₐ t j ≫ₐ (slot e Y).inv =
        (slot e X).hom ≫ₐ (X ◁ₐ s i ≫ₐ g ≫ₐ Y ◁ₐ t j) ≫ₐ (slot e Y).inv := by
    rw [wl_seq]
    simp only [← Mor.seq_assoc]
    rfl
  refine ⟨fun i => e.hom ≫ₐ s i, fun j => Y ◁ₐ t j ≫ₐ (slot e Y).inv, fun i => ?_, fun i j hij => ?_⟩
  · rw [aux, diag, tile]
    simp
  · rw [aux, off i j hij, Mor.zero_seq, Mor.seq_zero]

lemma two_steps (n : ℕ) (f : Mor (X ⊗ₒ V) (Y ⊗ₒ V)) (k : Mor (X ⊗ₒ B) (Y ⊗ₒ B)) :
    let M := bipro (fun _ : Fin (n+1) => V ⊗ₒ B)
    ∃ g : Mor (X ⊗ₒ M) (Y ⊗ₒ M), Steps g f (n+1) B ∧ Steps g k n V := by
  let Z := fun _ : Fin (n+1) => V ⊗ₒ B
  let h (i j : Fin (n+1)) :=
    if i = j then tile (IsoA.refl (V ⊗ₒ B)) f else
    if i.val + 1 = j.val then tile (tBraid B V) k else 0
  obtain ⟨g,hg⟩ := matrix_fill _ Z (tLeft X) (tLeft Y) h
  change ∀ i j, X ◁ₐ bipro.incl Z i ≫ₐ g ≫ₐ Y ◁ₐ bipro.proj Z j = h i j at hg
  refine ⟨g, via_tile (IsoA.refl _) (fun i => bipro.incl Z i.rev)
      (fun i => bipro.proj Z i.rev) ?_ ?_,
    via_tile (tBraid B V) (fun i => bipro.incl Z i.castSucc) (fun i => bipro.proj Z i.succ) ?_ ?_⟩
  · intro i
    rw [hg]; exact ite_eq_left rfl
  · intro i j hij
    have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    rw [hg]
    unfold h
    rw [ite_eq_right hlt.ne', ite_eq_right (by omega)]
  · intro i
    rw [hg]
    unfold h
    have hlt : i.castSucc < i.succ := Nat.lt_succ_self _
    rw [ite_eq_right hlt.ne]; exact ite_eq_left rfl
  · intro i j hij
    rw [hg]
    unfold h
    have hlt : i.castSucc < j.succ := Nat.lt_succ_of_lt hij
    rw [ite_eq_right hlt.ne]; exact ite_eq_right (Nat.succ_lt_succ hij).ne

end OAI.NumberTheory.Langlands.Transverse
