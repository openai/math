module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.WorkerPrice
public import OAI.CategoryTheory.Langlands.ReductionTail
public import OAI.NumberTheory.Langlands.LocalCore
public import OAI.NumberTheory.Langlands.GenericTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Shipping workers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open CategoryTheory.Langlands

open scoped Ac

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] {A B : FB C}

section
variable [GenericSeed.{u}] [LocalCore C]
lemma thick_genRed (W : ℝ) (S : Sb (gen C A)) :
    Rates.thick (genRed W S) ≤ rk S := by
  obtain ⟨X,_,i,_,h,rfl⟩ := gen_lift_cut S
  rw [genRed_range h.mono]
  apply (Rates.thick_range _).trans
  change _ ≤ (len (FG C)).rk _
  rw [(len (FG C)).rk_monic h.mono.gen, len_gen, Length.profile_win]
  split
  · exact le_rfl
  · exact (len C).nonneg _

lemma thick_genTail (W r : ℝ) (S : Sb (gen C A)) :
    Rates.thick (genTail W r S) ≤ rk S :=
  (Rates.thick_push_le ..).trans (thick_genRed ..)


end

variable [GenericKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]
    {Z : Type*} {claim : Z → ℝ → ℝ → Prop} {mass : Z → ℝ} {v W H e t k : ℝ}

/-- Shipment: extraction and pricing of a worker block. The term `W`
is the window to run the worker in; it can be shorter than that of
the viewport. -/
def Shipment (src : Z → Sb (gen C A)) (res : Z → Sb (gen C B))
    (v W e t : ℝ) (claim : Z → ℝ → ℝ → Prop) : Prop :=
  ∃ (X : FB C) (w : Z → Sb (gen C X)) (f : Mor (X ⊗ₒ B) A),
    f.StrictMono ∧ (∀ x, ((gen C).map f).push ((w x).tensor (Y := gen C B) (res x)) = src x) ∧
    Terms (fun x => genRed W (w x)) v W e t claim

variable {src : Z → Sb (gen C A)} {res : Z → Sb (gen C B)}

lemma Shipment.invoice (s : Shipment src res v W e t claim)
    (he : 0 ≤ e) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (wide : v * H ≤ W) {W' : ℝ} (wide' : W ≤ W')
    (bnd : ∀ x, rk (res x) ≤ k * mass x) :
    Invoice (fun x r => genTail W' (v*r) (src x))
      (fun x r => genTail W' (v*r) (res x)) mass H e (t * (k+k)) claim := by
  obtain ⟨X,w,f,hf,h,p⟩ := s
  have bd r (hr : r ≤ H) : v*r ≤ W := (mul_le_mul_of_nonneg_left hr hv).trans wide

  have inv := p.invoice (fun x r => genTail W (v*r) (res x)) ht hv
    (fun x r d h hd => by rw [Rates.spend, lower_genTail (bd r h) (mul_nonneg hv hd), mul_sub])
    (fun x _ _ => (thick_genTail ..).trans (bnd x))
  refine inv.transport (aid _) (up B wide') ((hf W).seq (monic_up A wide')) he ?_
    (fun x r hr => genTail_up (bd r hr) _ _)
  intro x r hr
  rw [Mor.seq_push, Mor.aid_push, ← genTail_tensor, ← genTail_push hf, h x, genTail_up (bd r hr)]

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion

