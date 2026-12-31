module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.CategoryTheory.Langlands.GeneratorMap.ProjectiveCover
import OAI.NumberTheory.Langlands.SplitExact

/-!
# One-stock observation environment

In the rank regime, from preparation (= faithfulness, handles, spread)
plus soundness we get an armor with one observation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Stock

open CategoryTheory.Langlands
open LatticeModifications
open scoped Ac

variable {N : Ac} [Tensor N] {S : Store} (W : Stock N S)

structure Prepared : Prop where
  faithful : W.F.Faithful
  handles (t : S.Region) (ht : S.Tiny t) :
    ∃ E : N, W.rank E = 1 ∧ ∃ f : W.arr E E, W.stored.IsHandle t f
  spread {ι : Type} [Fintype ι] {X Y : ι → N} (f : ∀ i, W.arr (X i) (Y i)) {b : S.Region} :
    S.Bank b → (∀ i, W.stored.Supports b (f i)) →
    ∃ (E : N) (u : IsoA (W.F (tUnit N)) (W.F E)), W.rank E = 1 ∧
      W.stored.Supports b u.hom ∧ ∀ i, ∃ g, W.F.map g = W.A.openR u (f i)

variable [W.Sound]

private lemma inv {X Y : W.C} (f : Mor X Y) : ∃ g : Mor Y X, f ≫ₐ g ≫ₐ f = f := by
  obtain ⟨s,hs⟩ := Sound.split _ f.factor_epic
  obtain ⟨t,ht⟩ := Sound.split _ f.range.proj_epic
  obtain ⟨r,hr,-⟩ := f.range.short.left_of_right_split t ht
  have h : f.range.incl ≫ₐ (r ≫ₐ s) ≫ₐ (f.factor ≫ₐ f.range.incl) = f.range.incl := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc, hr, Mor.aid_seq, ← Mor.seq_assoc, hs, Mor.aid_seq]
  refine ⟨r ≫ₐ s, ?_⟩
  rw [Mor.factor_incl] at h
  conv => lhs; lhs; rw [← f.factor_incl]
  rw [Mor.seq_assoc, h, Mor.factor_incl]

variable [QLinear N] (h : W.Prepared)

@[instance_reducible]
def rankBench (h : W.Prepared) : Bench where
  N := N
  J := W.C
  F := W.F
  A := W.A
  S := S
  s := W.stored
  rank := W.rank
  rank_nonneg := W.rank_nonneg
  rank_bip X Y := by
    rw [← W.len_eq, (len _).iso (W.F.bipIso X Y), Length.bip, len_eq, len_eq]
  rank_unit := W.port.rank_unit
  rank_tensor := W.port.rank_tensor
  iso_iff X Y := by
    rw [← W.len_eq, ← W.len_eq]
    exact ⟨fun ⟨e⟩ => (len _).iso e, Sound.rich⟩
  has_rank := Sound.avail
  handles := h.handles

@[instance_reducible]
def armor (h : W.Prepared) : Armor where
  B := W.rankBench h
  View := Unit
  nonempty := inferInstance
  socket _ := {
    H := { C := W.C }
    eye := {
      view := AF.id _
      active := W.A
      store := W.stored
      scale := W.port.W
      scale_pos := W.port.pos
      view_wr := by intros; rfl
      view_move := by intros; rfl
      len_view := W.port.len_val
      rk_wr := W.port.rk_wr
    }
    fit := {
      port := W.port
      ctrl := W.ctrl
      wr := by intros; rfl
      move := by intros; rfl
    }
  }
  scale _ := Sound.unit
  spread := fun _ => h.spread _
  joint he := h.faithful (he ())
  backlit _ := {
    spans Y := by
      obtain ⟨X,⟨e⟩⟩ := W.essSurj Y
      exact ⟨X,⟨.epi e.hom e.hom_epic⟩⟩
    rich := {
      onto f := ⟨f, rfl⟩
      columns _ f := by
        obtain ⟨g,hg⟩ := inv W f
        exact ⟨g, le_antisymm (g.range_seq_le f) ((congrArg Mor.range hg).ge.trans
          (f.range_seq_le _))⟩
      rows _ f := by
        obtain ⟨g,hg⟩ := inv W f
        rw [← Mor.seq_assoc] at hg
        exact ⟨g, le_antisymm ((Mor.ker_le_seq _ f).trans (congrArg Mor.ker hg).le)
          (f.ker_le_seq g)⟩
    }
  }

theorem armor_projective (v : (W.armor h).View) :
    GeneratorMap.ProjectiveFamily ((W.armor h).eye v).eval.obj := by
  intro _ _ _ f p hp
  obtain ⟨g,hg⟩ := Sound.split (W := W) p hp
  exact ⟨f ≫ₐ g, by rw [Mor.seq_assoc, hg, Mor.seq_aid]⟩

end OAI.NumberTheory.Langlands.Stock
