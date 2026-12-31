module

public import OAI.NumberTheory.Langlands.Law.Swap.Bank
public import OAI.NumberTheory.Langlands.NFlag.Bisect

/-! # Transporting gaps between bank evaluations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap.Bank

open scoped Ac
open bipro copies NFlag Branch Script

variable {A : Ac.{0}} {Y Z I : Type} [Finite Y] [Finite Z] [Finite I]
  (e : Y ≃ Bool × Z)
local notation "ν" => Length.sb (len A)

section
variable (W : A)

private def bunch :
    IsoA (copies (Y × I) W) (copies Bool (copies Z (copies I W))) :=
  (packProd W (Equiv.refl _)).symm.trans (packProd _ e).symm

private def peek (s : Bool) : Mor (copies (Y × I) W) (copies (Z × I) W) :=
  (bunch e W).hom ≫ₐ proj _ s ≫ₐ (packProd W (Equiv.refl _)).hom

private theorem peek_sel (s) : Selects (peek (I := I) e W s) := by
  rintro ⟨z,i⟩
  use (e.symm (s,z),i)
  simp only [peek,bunch,IsoA.trans_hom,IsoA.symm_hom,Mor.seq_assoc]
  rw [show (z,i) = (Equiv.refl _).symm (z,i) from rfl, pack_project,
    ← Mor.seq_assoc (proj _ s), ← pack_project e, Mor.seq_assoc, IsoA.inv_hom_seq,
    ← pack_project (Equiv.refl _), IsoA.inv_hom_seq]
  rfl

variable {W} [Abel A] [Measured A] {n : ℕ}

private theorem peek_gap (U : Sb (copies (Y × I) W)) :
    gap ((bunch e W).hom.push U) = (∑ s, ν ((peek e W s).push U)) - ν U := by
  simp only [gap, project, peek, Mor.seq_push,
    (len A).sb_push_monic (IsoA.hom_monic _)]

private theorem match_gap (G G' : NFlag n (Sb (copies (Y × I) W)))
    (h : ∀ {J : Type} [Finite J] (r : Mor (copies (Y × I) W) (copies J W)),
      Selects r → ∀ k, ν (r.push (G.ge k)) = ν (r.push (G'.ge k))) :
    gap ((G.group (Equiv.refl _)).group e).gather =
      gap ((G'.group (Equiv.refl _)).group e).gather := by
  simp only [group, along_seq, gather, Twin.gap_stack, ge_along]
  refine Finset.sum_congr rfl fun k _ => ?_
  have m : ν (G.ge (k.val+1)) = ν (G'.ge (k.val+1)) := by
    simpa using h (aid _) (fun j => ⟨j, by simp⟩) (k.val+1)
  rw [← bunch, peek_gap,peek_gap,m]
  simp only [show ∀ s, _ from fun s => h _ (peek_sel e W s)]

end

variable [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {S α : Type} [Fintype S] [Finite α] {ε : α} {H : Bool → A} {P W : A}
  (b : Bank S H P W) (x : ∀ s, Labeling ε (H s))
  {n} (F : NFlag n (Sb (copies (Tape α S (Y × I)) P)))

def showRows (c : S → Bool) :=
  (b.screen x F c).group (Equiv.refl _)

theorem gap_match (h : Aligned (fun s => (x s).op)) (c d) :
    gap ((b.showRows x F c).group e).gather =
      gap ((b.showRows x F d).group e).gather :=
  match_gap e _ _ (fun r sel => b.mass_screen x c d r F h sel)

end OAI.NumberTheory.Langlands.Law.Swap.Bank
