module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Camtensor
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Masked worker pricing (joint-book extension of Shipment)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera

open CategoryTheory.Langlands
open Insertion
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  {A B X : FB C}

lemma addOn_tail (a : Camera X) (g : IsoA (X ⊗ₒ B) A)
    (s : Sb (gen C X)) (t : Sb (gen C B)) (W r) :
    (a.addOn g).push W (genTail W r (((gen C).map g.hom).push (s.tensor t))) =
      (a.push W (genRed W s)).tensor (genTail W r t) := by
  rw [genTail_push g.hom_isIso.strictMono, genTail_tensor]
  simp only [push,addOn]
  rw [← Mor.seq_push,← AF.map_seq,g.hom_inv_seq]
  exact (Sb.push_tensor ..).trans (congrArg _ (Mor.aid_push _))

variable {Z : Type*} {w : Z → Sb (gen C X)}
  {H e t : ℝ} {claim : Z → ℝ → ℝ → Prop} {a : Camera X}

lemma Shows.terms {b} (h : a.Shows b)
    (p : Terms (fun z => b.push H (genRed H (w z))) 1 H e t claim) :
    Terms (fun z => a.push H (genRed H (w z))) 1 H e t claim := by
  obtain ⟨f,r⟩ := h
  intro s l u c
  apply Rates.Pays.of_push ((win H).map f)
  simp_rw [push,← Mor.seq_push,← AF.map_seq,r]
  exact p s l u c

lemma trough {src : Z → Sb (gen C A)} {res : Z → Sb (gen C B)}
    {mass : Z → ℝ} {k W : ℝ}
    (g : IsoA (X ⊗ₒ B) A) (h : ∀ z, src z = ((gen C).map g.hom).push ((w z).tensor (res z)))
    (p : Terms (fun z => a.push H (genRed H (w z))) 1 H e t claim)
    (he : 0 ≤ e) (ht : 0 ≤ t) (wide : H ≤ W)
    (bnd : ∀ z, rk (res z) ≤ k * mass z) :
    Invoice (fun z r => (a.addOn g).push W (genTail W r (src z)))
      (fun z r => genTail W r (res z)) mass H e (t * (k+k)) claim := by
  have inv := p.invoice (H := H) (fun z r => genTail H r (res z)) ht zero_le_one
    (fun z r d hr hd => by rw [Rates.spend, one_mul,lower_genTail hr hd])
    (fun z _ _ => (thick_genTail ..).trans (bnd z))
  refine inv.transport (aid _) (up B wide) (monic_up (a.addOn g).stage wide) he ?_
    (fun z r hr => genTail_up hr _ _)
  intro z r hr
  rw [Mor.aid_push,h z,← genTail_up hr wide]
  unfold push
  rw [← Mor.seq_push _ ((win W).map _),up_nat,Mor.seq_push]
  rw [← addOn_tail]
