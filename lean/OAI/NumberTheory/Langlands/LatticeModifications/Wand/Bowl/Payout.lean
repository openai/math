module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Two-array gain

Apply pricing with "old requests" only for one array (false)
and "new requests" only for the other array (true). At the given
prices the left side in `Pays` then loses all dependence on the first
array. Thus we can earn a length bound using just the other (true),
even though we want a length bound *mod* the first.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand.Bowl

open CategoryTheory.Langlands

noncomputable section

open scoped Ac
open Rates

variable {I : Bool → Type} [∀ j, Fintype (I j)]

private lemma split {B : Type*} [SemilatticeSup B] [OrderBot B] (f : Sigma I → B) :
    Finset.univ.sup f =
      (Finset.univ.sup fun i => f ⟨false, i⟩) ⊔ (Finset.univ.sup fun i => f ⟨true, i⟩) := by
  apply eq_of_forall_ge_iff; simp [Finset.sup_le_iff, Sigma.forall]

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C]
variable {A B : FB C} {u M err : ℝ}

private lemma thick_genRed (hu : 0 < u) (S : Sb (gen C A)) :
    thick (genRed u S) = rk S := by
  obtain ⟨X, _, i, _, h, rfl⟩ := gen_lift_cut S
  rw [genRed_range h.mono, thick]
  rw [(len C).profile_iso ((Sb.incl_monic _).iso (h.mono u) (Sb.range_incl _))]
  change _ = (len (FG C)).rk _
  rw [(len (FG C)).rk_monic h.mono.gen, len_gen, Length.profile_win]
  simp [hu]

variable [SemTensor C]

private lemma charge
    (x : Sigma I → Sb (win u A)) (y : Sigma I → Sb (gen C B))
    (hu : 0 < u)
    (pay : Pays u x M (fun z => if z.1 then 0 else u) (fun z => if z.1 then u / 2 else u) err) :
    M * rk (Finset.univ.sup fun i => spend (u / 2) (genRed u (y ⟨true, i⟩))) ≤
      gap (Finset.univ.sup fun i => (x ⟨true, i⟩).tensor (genRed u (y ⟨true, i⟩)))
          (Finset.univ.sup fun i => (x ⟨false, i⟩).tensor (genRed u (y ⟨false, i⟩))) +
      err * ((∑ i, rk (y ⟨true, i⟩)) + ∑ i, rk (y ⟨false, i⟩)) := by
  have p := pay B (fun z => if z.1 then ⊥ else genRed u (y z))
    (fun z => if z.1 then genRed u (y z) else ⊥)
  simpa [gap, split, Fintype.sum_sigma, thick_genRed hu, spend_killed (killed_win _ _)] using p

variable [TailTensor C]

public lemma payout
    {T : FB C}
    (x : Sigma I → Sb (gen C A)) (y : Sigma I → Sb (gen C B))
    (xy : Sigma I → Sb (gen C T))
    (s : IsoA (A ⊗ₒ B) T)
    (split : ∀ i, ((gen C).map s.hom).push ((x i).tensor (y i)) = xy i)
    (hu : 0 < u)
    (pay : Pays u (fun z => genRed u (x z)) M
      (fun z => if z.1 then 0 else u) (fun z => if z.1 then u / 2 else u) err) :
    M * rk (Finset.univ.sup fun i => spend (u / 2) (genRed u (y ⟨true, i⟩))) ≤
      gap (Finset.univ.sup fun i => genRed u (xy ⟨true, i⟩))
          (Finset.univ.sup fun i => genRed u (xy ⟨false, i⟩)) +
      err * ((∑ i, rk (y ⟨true, i⟩)) + ∑ i, rk (y ⟨false, i⟩)) := by
  have q := charge (fun z => genRed u (x z)) y hu pay
  have eqn (i) :
      (genRed u (x i)).tensor (genRed u (y i)) =
      ((win u).map s.inv).push (genRed u (xy i)) := by
    rw [← genRed_tensor, ← split,
      genRed_push s.hom_isIso.strictMono,
      ← Mor.seq_push, ← (win u).map_seq]
    simp
  simp only [eqn, ← push_fin_sup] at q
  exact q.trans (add_le_add_left (Mor.gap_push ..) _)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wand.Bowl
