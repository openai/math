module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Kernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Common spectator to split finitely many kernels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K]
    {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N} {ρ : K → ℝ}
    {ι : Type} [Fintype ι]

namespace Shop

variable (shop : Shop e G ρ)
include shop

/-- Split solution in the heart with prescribed wire-shaped kernel. -/
private lemma split_one {X Y : B.N} (f : Mor X Y) :
    ∃ (Z : B.N) (p : Mor (e.eval X) (e.eval Z)) (i : Mor (e.eval Z) (e.eval X)),
      i ≫ₐ p = aid _ ∧ i ≫ₐ e.eval.map f = 0 ∧ B.rank Z = e.toll.loss f := by
  let w := (e.eval.map f).ker
  obtain ⟨Z,⟨h⟩⟩ := shop.spans w.obj
  obtain ⟨_,q⟩ := shop.split _ w.proj_epic
  obtain ⟨p,r,-⟩ := w.short.left_of_right_split _ q
  refine ⟨Z,p ≫ₐ h.inv,h.hom ≫ₐ w.incl,?_, ?_, ?_⟩
  · rw [Mor.seq_assoc, ← Mor.seq_assoc w.incl,r]
    simp
  · rw [Mor.seq_assoc, (e.eval.map f).exact_ker.seq_eq_zero]
    simp
  rw [toll_loss,← e.tariff_eval]
  exact e.tariff.iso h

private lemma lift {X Y : ι → B.N} (f : ∀ j, Mor (e.eval (X j)) (e.eval (Y j))) :
    ∃ (E : B.N) (u : IsoA (e.eval (tUnit _)) (e.eval E)),
      B.rank E = 1 ∧ ∀ j, ∃ g, e.eval.map g = e.active.openR u (f j) := by
  choose a m using fun j => shop.rich.onto (f j)
  obtain ⟨E,u,r,-,h⟩ := shop.spread a B.S.bank_top (fun _ => B.s.supports_top _)
  refine ⟨E,e.view.iso u,r,fun j => ?_⟩
  obtain ⟨g,v⟩ := h j
  refine ⟨g,?_⟩
  rw [← m j,← e.map_openR,← v]
  rfl

private lemma many {X Y : ι → B.N} (f : ∀ j, Mor (X j) (Y j)) :
    ∃ E, B.rank E = 1 ∧ ∀ j, Plated e (f j ▷ₐ E) := by
  choose Z p i ok using fun j => shop.split_one (f j)
  let D : ι ⊕ ι → B.N := Sum.elim X Z
  let R : ι ⊕ ι → B.N := Sum.elim Z X
  let g : ∀ j, Mor (e.eval (D j)) (e.eval (R j))
    | .inl j => p j
    | .inr j => i j
  obtain ⟨E,u,r,k⟩ := shop.lift g
  refine ⟨E,r,fun j => ?_⟩
  obtain ⟨pj,pje⟩ : ∃ pj, e.eval.map pj = e.active.openR u (p j) := k (.inl j)
  obtain ⟨ij,ije⟩ : ∃ ij, e.eval.map ij = e.active.openR u (i j) := k (.inr j)
  refine ⟨⟨_,pj,ij⟩, ?_, ?_, ?_⟩
  · change ij ≫ₐ pj = aid _
    apply shop.faithful
    rw [AF.map_aid,AF.map_seq,ije,pje,← Active.openR_seq,(ok j).1,
      Active.openR_aid]
  · change ij ≫ₐ _ = 0
    apply shop.faithful
    rw [AF.map_zero,AF.map_seq,ije]
    rw [← e.active.openR_passive u (f j),← Active.openR_seq,(ok j).2.1,Active.openR_zero]
  change B.rank (Z j ⊗ₒ E) = _
  rw [B.rank_tensor,(ok j).2.2,loss_whisk]

lemma align {X Y : ι → B.N} (f : ∀ j, Mor (X j) (Y j)) :
    ∃ E, ρ E = 1 ∧ ∀ j, Plated e (f j ▷ₐ G E) := by
  obtain ⟨D,r,p⟩ := shop.many f
  obtain ⟨E,⟨t⟩⟩ := shop.covers D
  refine ⟨E,by rw [← shop.rank,B.rank_eq (B.F.iso t),r],fun j => ?_⟩
  exact (p j).move ((IsoA.refl _).tensor t.symm) ((IsoA.refl _).tensor t.symm)
    (by simp [tMap_seq_tMap])

end Shop

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
