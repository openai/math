module

public import OAI.NumberTheory.Langlands.Law.Swap.Bank.Screen
public import OAI.NumberTheory.Langlands.Law.Swap.Stack

/-! # Definability of selector flag operations -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open bipro copies NFlag Branch Script Bus

variable {A : Ac.{0}} [Abel A] [QLinear A] {W : A} (S : Syntax W)
  {n : ℕ}

section

variable [Tensor A] [Measured A] [TensorMeasured A]
  {Z α I : Type} [Fintype Z] [Finite α] [Finite I] {ε : α} {H : Bool → A} {P : A}

theorem Bank.reads_screen (b : Bank Z H P W) (x : ∀ s, Labeling ε (H s))
    (F : NFlag n (Sb (copies (Tape α Z I) P))) (c : Z → Bool)
    (hw : ∀ z s a, S.writes ((b.port z s).insert ((x s).op a)))
    (k) (hs : S.reads ((b.seed.array _).sub (F.ge k))) :
    S.reads ((b.screen x F c).ge k) := by
  classical
  apply S.push _ _ hs
  rintro j ⟨w,i⟩
  rw [Feed.emit_entry]
  split
  · exact (b.script x c).spell_induction _ S.one (fun _ _ => S.comp) (fun z _ => hw z _ _)
  · exact S.zero

end

variable {Y Z I : Type} [Finite Y] [Finite Z] [Finite I]
  (u : Y → IsoA W W) (e : Y ≃ Bool × Z)

noncomputable abbrev bankStep (u : IsoA W W) (I : Type) [Finite I] :=
  bipro.iso (fun _ : I => u)

noncomputable def scan (G : NFlag n (Sb (copies Y (copies I W)))) :=
  ((G.along (bipro.iso (fun y => bankStep (u y) I))).group e).gather

omit [Abel A] [QLinear A] in
private theorem inv_proj {Y Z I : Type} [Finite Y] [Finite Z] [Finite I]
    {X : A} (e : Y ≃ Z × I) (z : Z) (i : I) :
    (packProd X e).inv ≫ₐ proj _ z ≫ₐ proj _ i = proj _ (e.symm (z,i)) := by
  rw [← pack_project e, IsoA.inv_hom_seq]

theorem sees_scan (F : NFlag n (Sb (copies (Y × I) W)))
    (hw : ∀ y, S.writes (u y).hom) (hr : ∀ k, S.reads (F.ge k)) :
    S.Sees ((((flat I W).many Z).many (Fin n)).many Bool)
      (scan u e (F.group (Equiv.refl _))) := by
  apply Syntax.sees_stack
  intro k
  rw [group, group, along_seq, along_seq, ge_along]
  apply ((Syntax.sees_flat _).mpr (hr _)).push
  rintro ⟨s,z,i⟩ j
  simp only [flat_pin,IsoA.trans_hom,IsoA.symm_hom,Mor.seq_assoc]
  rw [many_tap,many_tap,flat_tap]
  rw [← Mor.seq_assoc (proj _ s), ← Mor.seq_assoc (packProd _ e).inv, inv_proj]
  simp [bankStep]

  rw [← Mor.seq_assoc (proj _ _), ← Mor.seq_assoc (packProd ..).inv, inv_proj,
    Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : j = (e.symm (s,z),i)
  · rw [h,incl_proj_seq]; exact hw _
  · rw [incl_proj_ne_seq _ h]; exact S.zero

open Port

omit [Abel A] [QLinear A] in
theorem bankStep_port [Tensor A] (v : IsoA W W) :
    (rep I W).trans (ofIso (bankStep v I)) = (ofIso v).trans (rep I W) := by
  rw [← rep_array, array_iso]

end OAI.NumberTheory.Langlands.Law.Swap
