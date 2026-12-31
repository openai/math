module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Shelving
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Budget
import OAI.Combinatorics.Langlands.GapSup

/-!
# Securities and raising
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open Pillar (Orchard)
open scoped Ac

namespace Register

open Combinatorics.Langlands

variable {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g} {X : Wire g}

section
variable {S : Type*} {p : Register U g S X} {a b : S → ℝ}
    {E F : Plate g X}

lemma Fiscal.full_zero {r} (h : p.Fiscal r) : p.Full 0 ⊤ := by
  rw [← p.slice_zero]
  exact h.full_slice (t := 0) ⟨le_rfl, .of_forall fun i => by
    rw [mul_zero]
    exact (g i).c.pos.le⟩

lemma pre_inf : p.pre (E ⊓ F) = p.pre E ⊓ p.pre F :=
  funext fun _ => Mor.pull_inf ..

/-- Clearing by intersection at the raised fee. -/
lemma Cleared.inf {warm} (h : p.Cleared warm a E)
    (hab : a ≤ b) (k : p.Full b F) :
    p.Cleared warm b (E ⊓ F) := by
  unfold Cleared
  rw [pre_inf]
  refine ⟨Epic.Crate.Pays.mono k.pay ?_, ?_⟩
  · exact .of_forall fun _ => inf_le_right
  · intro c room hw hbc V paid
    have he := Epic.Crate.Cleared.covers h room hw (hab.trans hbc) V paid
    have hf := Epic.Crate.Full.spans k V (paid.anti hbc)
    exact Budget.tinyTriangle (c := p.money) he hf (.of_forall fun _ =>
      ⟨gap_nonneg .., gap_inf₂_right ..⟩)
end

variable {σ : Type} {O : Orchard σ} {x : σ → ℝ}
    {p : Register U g O.S X}

lemma raise (w : Weather U O L) (h : p.Promising O L x)
    {a b y} (auth : p.Authorized O L x a y) (le : a ≤ b) (room : p.crate.Room b) :
    ∃ z, (∀ᶠ i in U.f, Command (L i) (y i) (z i)) ∧ p.Authorized O L x b z := by
  obtain ⟨F, T, lease, cl⟩ := auth
  have light := Lease.light lease
  have fu := (h.tag room).wr light h.fiscal.special.healthy room
  let T' := T ⊓ (p.sticker L b).wr F
  have sal : ∀ᶠ i in U.f, (L i).sal (T' i) :=
    (Lease.sal lease).mono fun i sal =>
      (L i).inf sal ((L i).wr (p.sticker_sal L b i) _)
  obtain ⟨z, lease'⟩ := issueAE w.stock light sal
  exact ⟨z, Lease.command lease lease' (.of_forall fun _ => inf_le_left), F, T',
    lease', cl.inf le fu⟩


lemma securities (w : Weather U O L) (h : p.Promising O L x) :
    p.Securities O L x where
  shelved _ _ := h.shelved w
  rank auth := by
    obtain ⟨_, _, lease, _⟩ := auth
    exact Lease.rank lease
  raise auth le room := by
    obtain ⟨z, cmd, auth'⟩ := raise w h auth le room
    exact ⟨z, (cmd.and w.stock).mono fun _ h => h.1.beats h.2, auth'⟩
  top F y lease := by
    have k : Lease U L (F := F) ⊤ y := lease
    exact ⟨F, ⊤, k, (h.fiscal.wr k.light).full_zero.clear⟩
  scalar deep :=
    h.fiscal.spans (h.fiscal.full_slice deep)
      (h.tag (Epic.Crate.deep_room deep)).pay

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
